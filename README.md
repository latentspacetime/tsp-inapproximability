# TSP Inapproximability Verification and Formalization Bundle

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24550847.svg)](https://doi.org/10.5281/zenodo.24550847)

Machine-checked certificates, offline-reproducible Python and Rust verifiers, Lean 4 formalizations (`lean_kernel/` and `lean_mathlib/`), and arXiv manuscript source for:

- **Asymmetric TSP (ATSP):** `66/65 - delta` (vs. published `75/74`, Karpinski–Lampis–Schmied 2015, `+13.85%` excess above 1).
- **Symmetric Metric TSP:** `105/104 - delta` (vs. published `111/110`, Nagda–Raghavan–Thakurta `arXiv:2509.18057v7`, `+5.77%` excess above 1).
- **Unrestricted Graphic TSP:** `241/240 - delta` (vs. published `2639/2634` via `(1,2)`-TSP universal hub `arXiv:2611.09421v1` and `535/534` Karpinski–Schmied 2015, `+119.5%` excess; and `+5.83%` vs. our derived `255/254` hub-repaired lift of Nagda et al. at `tau = 10`).
- **Specified-Endpoint Metric Path TSP:** `105/104 - delta` (three-line vertex-duplication corollary).

**Manuscript PDF:** [paper/paper_tsp.pdf](paper/paper_tsp.pdf) | **arXiv Source Tarball:** [arxiv_tsp.tar.gz](arxiv_tsp.tar.gz)

## Quick Verification

Run the complete offline verification pipeline:
```bash
chmod +x verify_all.sh
./verify_all.sh
```

## Per-Artifact Commands, Backends, and Measured Timings

| Artifact | Exact Command | Arithmetic Backend | `-O` Policy | Measured Wall Time |
| --- | --- | --- | --- | --- |
| Metric `105/104` + Graphic `241/240` (Python) | `python3 -I -O verifiers/python/verify_tsp_105_104_exact.py certificates/cert_tsp_105_104.json` | Pure Python `fractions.Fraction` (zero floats, zero `assert`) | Supported (`-I -O`) | `~1.55 s` |
| Metric `105/104` + Graphic `241/240` (Rust) | `cd verifiers/rust/tsp_105_104 && cargo build --release --locked --offline && ./target/release/verify_tsp_105_104 ../../../certificates/cert_tsp_105_104.json` | Checked `u128`/`i128` directed rounding (`overflow-checks = true`, `rustc 1.96.0`) | N/A | Build `~8 s`; Run `~30 ms` |
| ATSP `66/65` + KLS `G^{3A}` (Python) | `python3 -I -O verifiers/python/verify_atsp_66_65_exact.py certificates/cert_atsp_66_65.json && python3 -I -O verifiers/python/verify_kls_g3a_exact.py` | Pure Python `fractions.Fraction` | Supported (`-I -O`) | `~12 ms` + `~20 ms` |
| ATSP `66/65` (Rust) | `cd verifiers/rust/atsp_66_65 && cargo build --release --locked --offline && ./target/release/verify_atsp_66_65 ../../../certificates/cert_atsp_66_65.json` | Checked `u128`/`i128` directed rounding (`overflow-checks = true`, `rustc 1.96.0`) | N/A | Build `~6 s`; Run `~1 ms` |
| JSON == Lean named-field check | `python3 -I -O scripts/check_json_lean_eq.py` | Lean 4 kernel `by decide` on named struct fields (`1296` Metric + `90` ATSP rationals) | Supported (`-I -O`) | `~1.5 s` |
| Lean 4 zero-dependency certificates | `cd lean_kernel && lake clean TspPhase3 && lake build` | Lean `v4.14.0` pure kernel `by decide` (zero axioms on bundles) | N/A | `~42 s` |
| Lean 4 + Mathlib proofs (`62` thms) | `cd lean_mathlib && lake clean MathForgeTsp && lake build` | Lean `v4.14.0` + Mathlib `v4.14.0` (standard Lean axioms only) | N/A | `~43 s` |
| Negative trap suite (`26` traps + `2` controls) | `python3 -I -O negative_traps/run_tsp_negative_traps.py` | Python + Rust + Lean kernel + Lean Mathlib | Supported (`-I -O`) | `~28 s` |
| Post-freeze metadata delta check | `python3 scripts/verify_release_delta.py` | `render_metadata.py` + TeX Live `pdflatex` 3-pass compile | Supported | `~3 s` |

## Formalization Scope

See `FORMALIZATION_COVERAGE_LEDGER.md` and `STATEMENT_FIDELITY_LEDGER.md` for the exact theorem-by-theorem mapping between `paper/proof_body.tex` and the Lean 4 modules.

## Updating Author Metadata Before arXiv Upload

Edit only the four literal string fields (`author`, `affiliation`, `ai_disclosure`, `repo_url`) in `paper/metadata.json` and run:
```bash
python3 scripts/verify_release_delta.py
```
This regenerates `paper/metadata.tex` with strict LaTeX escaping, rebuilds `arxiv_tsp.tar.gz`, verifies every non-metadata file matches the audited tarball byte-for-byte, and compiles the tarball with TeX Live `pdflatex`.
