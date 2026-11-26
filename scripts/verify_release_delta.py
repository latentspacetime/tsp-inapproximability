#!/usr/bin/env python3
"""Frozen post-freeze metadata delta verifier for arXiv release tarballs.

Enforces the sole permitted post-freeze change (updating literal fields in paper/metadata.json):
  1. Runs frozen scripts/render_metadata.py to regenerate paper/metadata.tex.
  2. Rebuilds the deterministic arXiv tarball from paper/.
  3. Unpacks BOTH the frozen audited tarball and the newly rebuilt tarball in /tmp,
     asserting that EVERY non-metadata member matches byte-for-byte (identical path & SHA-256)
     and that archived metadata.tex matches freshly generated paper/metadata.tex.
  4. Compiles the rebuilt tarball with TeX Live pdflatex in /tmp (multiple passes until
     cross-references settle), renders preview PNGs via Ghostscript if available,
     and prints both the updated release SHA-256 and the unchanged mathematical-content digest.
"""
from __future__ import annotations

import hashlib
import json
import os
import shutil
import subprocess
import sys
import tarfile
import tempfile
from pathlib import Path

from render_metadata import render_metadata

TARBALL_SPECS = {
    "tsp": ("arxiv_tsp.tar.gz", "paper_tsp.tex"),
    "mech": ("arxiv_mech_design.tar.gz", "paper_mech_design.tex"),
}


def sha256_bytes(b: bytes) -> str:
    return hashlib.sha256(b).hexdigest()


def sha256_file(p: Path) -> str:
    return sha256_bytes(p.read_bytes())


def detect_bundle(repo_root: Path) -> tuple[str, str]:
    if (repo_root / "paper" / "paper_tsp.tex").is_file():
        return TARBALL_SPECS["tsp"]
    if (repo_root / "paper" / "paper_mech_design.tex").is_file():
        return TARBALL_SPECS["mech"]
    raise SystemExit(f"REJECT: cannot detect bundle main .tex in {repo_root / 'paper'}")


def build_deterministic_tarball(paper_dir: Path, main_tex: str, dest_tar: Path) -> None:
    members = sorted(
        [
            p
            for p in paper_dir.iterdir()
            if p.is_file() and p.name in (main_tex, "proof_body.tex", "metadata.tex", "00README.json", "00README.XXX")
        ],
        key=lambda p: p.name,
    )
    if main_tex not in [m.name for m in members] or "proof_body.tex" not in [m.name for m in members]:
        raise SystemExit(f"REJECT: required TeX files missing in {paper_dir}")

    with tarfile.open(dest_tar, "w:gz", format=tarfile.GNU_FORMAT, mtime=0) as tf:
        for m in members:
            info = tarfile.TarInfo(name=m.name)
            data = m.read_bytes()
            info.size = len(data)
            info.mtime = 0
            info.mode = 0o644
            info.uid = 0
            info.gid = 0
            info.uname = ""
            info.gname = ""
            with tempfile.NamedTemporaryFile() as tmp:
                tmp.write(data)
                tmp.flush()
                tmp.seek(0)
                tf.addfile(info, tmp)


def unpack_and_hash(tar_path: Path, dest_dir: Path) -> dict[str, str]:
    with tarfile.open(tar_path, "r:gz") as tf:
        tf.extractall(dest_dir, filter="data")
    hashes = {}
    for p in sorted(dest_dir.rglob("*")):
        if p.is_file():
            hashes[str(p.relative_to(dest_dir))] = sha256_file(p)
    return hashes


def find_pdflatex() -> str:
    for candidate in (
        shutil.which("pdflatex"),
        str(Path.home() / "Library/TinyTeX/bin/universal-darwin/pdflatex"),
        str(Path.home() / ".local/bin/pdflatex"),
        "/Library/TeX/texbin/pdflatex",
    ):
        if candidate and Path(candidate).is_file():
            return candidate
    raise SystemExit("REJECT: TeX Live pdflatex not found on host.")


def compile_pdflatex(work_dir: Path, main_tex: str) -> tuple[str, Path]:
    pdflatex = find_pdflatex()
    ver = subprocess.run([pdflatex, "--version"], capture_output=True, text=True, check=True).stdout.splitlines()[0]
    for pass_idx in range(1, 4):
        p = subprocess.run(
            [pdflatex, "-interaction=nonstopmode", "-halt-on-error", main_tex],
            cwd=str(work_dir),
            capture_output=True,
            text=True,
        )
        if p.returncode != 0:
            raise SystemExit(f"REJECT: pdflatex pass {pass_idx} failed:\n{p.stdout[-2000:]}\n{p.stderr}")
    log_path = work_dir / (Path(main_tex).stem + ".log")
    log_text = log_path.read_text(encoding="utf-8", errors="replace")
    for bad in ("Undefined control sequence", "LaTeX Warning: Reference", "LaTeX Warning: Citation", "Rerun to get"):
        if bad in log_text:
            raise SystemExit(f"REJECT: unresolved TeX Live warning/error ({bad!r}) in {log_path}")
    return ver, work_dir / (Path(main_tex).stem + ".pdf")


def main() -> None:
    repo_root = Path(__file__).resolve().parent.parent
    paper_dir = repo_root / "paper"
    tar_name, main_tex = detect_bundle(repo_root)
    frozen_tar = repo_root / "paper" / f"{tar_name}.frozen_audited"
    live_tar = repo_root / tar_name
    if not frozen_tar.is_file():
        frozen_tar = live_tar
    if not frozen_tar.is_file():
        raise SystemExit(f"REJECT: frozen audited tarball not found at {frozen_tar}")

    # 1. Regenerate metadata.tex from metadata.json via frozen renderer
    meta_tex = render_metadata(paper_dir)
    fresh_meta_hash = sha256_file(meta_tex)

    # 2. Rebuild tarball into temp first, verify delta, then write live_tar
    with tempfile.TemporaryDirectory(prefix="release_delta_") as td:
        tdir = Path(td)
        rebuilt_tar = tdir / tar_name
        build_deterministic_tarball(paper_dir, main_tex, rebuilt_tar)

        old_dir = tdir / "old_unpacked"
        new_dir = tdir / "new_unpacked"
        old_dir.mkdir()
        new_dir.mkdir()
        old_hashes = unpack_and_hash(frozen_tar, old_dir)
        new_hashes = unpack_and_hash(rebuilt_tar, new_dir)

        if set(old_hashes.keys()) != set(new_hashes.keys()):
            raise SystemExit(
                f"REJECT: tarball member set changed! old={sorted(old_hashes)} new={sorted(new_hashes)}"
            )
        non_meta_digests = {}
        for name in sorted(new_hashes.keys()):
            if name == "metadata.tex":
                if new_hashes[name] != fresh_meta_hash:
                    raise SystemExit("REJECT: archived metadata.tex does not match freshly rendered paper/metadata.tex")
            else:
                if old_hashes[name] != new_hashes[name]:
                    raise SystemExit(
                        f"REJECT: audited non-metadata member '{name}' changed! "
                        f"frozen={old_hashes[name]} rebuilt={new_hashes[name]}"
                    )
                non_meta_digests[name] = new_hashes[name]

        # 3. Compile rebuilt tarball cleanly in /tmp with TeX Live pdflatex
        tex_ver, pdf_path = compile_pdflatex(new_dir, main_tex)

        # 4. Render preview PNGs if gs is available
        preview_dir = tdir / "previews"
        preview_dir.mkdir()
        gs = shutil.which("gs")
        preview_pages = 0
        if gs:
            subprocess.run(
                [gs, "-q", "-dNOPAUSE", "-dBATCH", "-sDEVICE=png16m", "-r120",
                 f"-sOutputFile={preview_dir}/page_%02d.png", str(pdf_path)],
                check=True,
            )
            preview_pages = len(list(preview_dir.glob("page_*.png")))

        # Preserve frozen_audited copy if not yet saved separately, then write live tarball
        frozen_backup = repo_root / "paper" / f"{tar_name}.frozen_audited"
        if not frozen_backup.is_file() and live_tar.is_file():
            shutil.copy2(live_tar, frozen_backup)
        shutil.copy2(rebuilt_tar, live_tar)
        shutil.copy2(pdf_path, paper_dir / pdf_path.name)

        math_digest = sha256_bytes(json.dumps(non_meta_digests, sort_keys=True).encode("utf-8"))
        report = {
            "status": "DELTA_VERIFIED_OK",
            "tex_engine": tex_ver,
            "tarball": str(live_tar),
            "updated_tarball_sha256": sha256_file(live_tar),
            "audited_math_content_sha256": math_digest,
            "metadata_tex_sha256": fresh_meta_hash,
            "non_metadata_members": non_meta_digests,
            "rendered_preview_pages": preview_pages,
        }
        print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
