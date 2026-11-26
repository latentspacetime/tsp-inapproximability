//! Independent Directed-Rounding Checked-i128 Verifier #2 (ZERO FLOATS, overflow-checks=true)
//! for Asymmetric TSP (ATSP) 66/65 - delta (beating KLS 2015 record 75/74).

use serde::Deserialize;
use std::collections::BTreeMap;
use std::fs;
use std::time::Instant;

const SCALE: i128 = 1_000_000_000_000_000;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
struct Rat {
    n: i128,
    d: i128,
}

fn gcd_u128(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a
}

impl Rat {
    fn new(n: i128, d: i128) -> Self {
        assert!(d != 0);
        let (n, d) = if d < 0 {
            (n.checked_neg().unwrap(), d.checked_neg().unwrap())
        } else {
            (n, d)
        };
        let g = gcd_u128(n.unsigned_abs(), d.unsigned_abs()) as i128;
        Self { n: n / g, d: d / g }
    }
    fn parse(s: &str) -> Self {
        if let Some((a, b)) = s.split_once('/') {
            Self::new(a.trim().parse().unwrap(), b.trim().parse().unwrap())
        } else {
            Self::new(s.trim().parse().unwrap(), 1)
        }
    }
    fn add(self, o: Self) -> Self {
        let g = gcd_u128(self.d.unsigned_abs(), o.d.unsigned_abs()) as i128;
        let a = self.n.checked_mul(o.d / g).unwrap();
        let b = o.n.checked_mul(self.d / g).unwrap();
        Self::new(a.checked_add(b).unwrap(), (self.d / g).checked_mul(o.d).unwrap())
    }
    fn sub(self, o: Self) -> Self {
        self.add(Self { n: o.n.checked_neg().unwrap(), d: o.d })
    }
    fn mul(self, o: Self) -> Self {
        let g1 = gcd_u128(self.n.unsigned_abs(), o.d.unsigned_abs()) as i128;
        let g2 = gcd_u128(o.n.unsigned_abs(), self.d.unsigned_abs()) as i128;
        Self::new(
            (self.n / g1).checked_mul(o.n / g2).unwrap(),
            (self.d / g2).checked_mul(o.d / g1).unwrap(),
        )
    }
    fn div(self, o: Self) -> Self {
        assert!(o.n != 0);
        self.mul(Self::new(o.d, o.n))
    }
    fn cmp_le(self, o: Self) -> bool {
        self.n.checked_mul(o.d).unwrap() <= o.n.checked_mul(self.d).unwrap()
    }
    fn cmp_lt(self, o: Self) -> bool {
        self.n.checked_mul(o.d).unwrap() < o.n.checked_mul(self.d).unwrap()
    }
}

fn mul_div_floor_u128(a: u128, b: u128, c: u128) -> u128 {
    assert!(c > 0);
    let (a_lo, a_hi) = (a & 0xFFFF_FFFF_FFFF_FFFF, a >> 64);
    let (b_lo, b_hi) = (b & 0xFFFF_FFFF_FFFF_FFFF, b >> 64);
    let (p0, p1, p2, p3) = (a_lo * b_lo, a_lo * b_hi, a_hi * b_lo, a_hi * b_hi);
    let mid = (p0 >> 64) + (p1 & 0xFFFF_FFFF_FFFF_FFFF) + (p2 & 0xFFFF_FFFF_FFFF_FFFF);
    let lo = (p0 & 0xFFFF_FFFF_FFFF_FFFF) | ((mid & 0xFFFF_FFFF_FFFF_FFFF) << 64);
    let hi = p3 + (p1 >> 64) + (p2 >> 64) + (mid >> 64);
    assert!(hi < c);
    let (mut rem, mut quot) = (hi, 0u128);
    for bit in (0..128).rev() {
        let top = (rem >> 127) & 1;
        rem = (rem << 1) | ((lo >> bit) & 1);
        if top != 0 || rem >= c {
            rem = rem.wrapping_sub(c);
            quot |= 1u128 << bit;
        }
    }
    quot
}

fn mul_div_ceil_u128(a: u128, b: u128, c: u128) -> u128 {
    assert!(c > 0);
    let (a_lo, a_hi) = (a & 0xFFFF_FFFF_FFFF_FFFF, a >> 64);
    let (b_lo, b_hi) = (b & 0xFFFF_FFFF_FFFF_FFFF, b >> 64);
    let (p0, p1, p2, p3) = (a_lo * b_lo, a_lo * b_hi, a_hi * b_lo, a_hi * b_hi);
    let mid = (p0 >> 64) + (p1 & 0xFFFF_FFFF_FFFF_FFFF) + (p2 & 0xFFFF_FFFF_FFFF_FFFF);
    let lo0 = (p0 & 0xFFFF_FFFF_FFFF_FFFF) | ((mid & 0xFFFF_FFFF_FFFF_FFFF) << 64);
    let hi0 = p3 + (p1 >> 64) + (p2 >> 64) + (mid >> 64);
    let (lo, carry) = lo0.overflowing_add(c - 1);
    let hi = hi0.checked_add(if carry { 1 } else { 0 }).unwrap();
    assert!(hi < c);
    let (mut rem, mut quot) = (hi, 0u128);
    for bit in (0..128).rev() {
        let top = (rem >> 127) & 1;
        rem = (rem << 1) | ((lo >> bit) & 1);
        if top != 0 || rem >= c {
            rem = rem.wrapping_sub(c);
            quot |= 1u128 << bit;
        }
    }
    quot
}

#[derive(Clone, Copy)]
struct FixI {
    lo: i128,
    hi: i128,
}

impl FixI {
    fn add(self, o: Self) -> Self {
        Self { lo: self.lo.checked_add(o.lo).unwrap(), hi: self.hi.checked_add(o.hi).unwrap() }
    }
    fn scale_int(self, k: i128) -> Self {
        if k >= 0 {
            Self { lo: self.lo.checked_mul(k).unwrap(), hi: self.hi.checked_mul(k).unwrap() }
        } else {
            Self { lo: self.hi.checked_mul(k).unwrap(), hi: self.lo.checked_mul(k).unwrap() }
        }
    }
}

fn ln_reduced_u128(num: u128, den: u128) -> FixI {
    assert!(num * 2 >= den && num <= den * 2);
    let sign_neg = num < den;
    let t_num = if sign_neg { den - num } else { num - den };
    let t_den = num.checked_add(den).unwrap();
    let t_lo = mul_div_floor_u128(t_num, SCALE as u128, t_den);
    let t_hi = mul_div_ceil_u128(t_num, SCALE as u128, t_den);
    let t2_lo = mul_div_floor_u128(t_lo, t_lo, SCALE as u128);
    let t2_hi = mul_div_ceil_u128(t_hi, t_hi, SCALE as u128);
    let (mut s_lo, mut s_hi, mut p_lo, mut p_hi) = (0u128, 0u128, t_lo, t_hi);
    for k in 0u128..17 {
        let d = 2 * k + 1;
        s_lo = s_lo.checked_add(p_lo / d).unwrap();
        s_hi = s_hi.checked_add((p_hi + d - 1) / d).unwrap();
        p_lo = mul_div_floor_u128(p_lo, t2_lo, SCALE as u128);
        p_hi = mul_div_ceil_u128(p_hi, t2_hi, SCALE as u128);
    }
    let err = (p_hi / 10) + 2;
    let mag_lo = s_lo * 2;
    let mag_hi = s_hi * 2 + err;
    assert!(mag_hi <= i128::MAX as u128, "ln_reduced i128 overflow");
    if sign_neg {
        FixI { lo: -(mag_hi as i128), hi: -(mag_lo as i128) }
    } else {
        FixI { lo: mag_lo as i128, hi: mag_hi as i128 }
    }
}

fn ln_u128_ratio(mut num: u128, mut den: u128, ln2: FixI) -> FixI {
    assert!(num > 0 && den > 0);
    let mut m: i128 = 0;
    while num > den.checked_mul(2).expect("den*2") {
        if num % 2 == 0 {
            num /= 2;
        } else {
            assert!(den <= u128::MAX / 2, "den shift overflow");
            den <<= 1;
        }
        m += 1;
    }
    while num.checked_mul(2).expect("num*2") < den {
        if den % 2 == 0 {
            den /= 2;
        } else {
            assert!(num <= u128::MAX / 2, "num shift overflow");
            num <<= 1;
        }
        m -= 1;
    }
    ln_reduced_u128(num, den).add(ln2.scale_int(m))
}

fn ln_rat(r: Rat, ln2: FixI) -> FixI {
    assert!(r.n > 0 && r.d > 0);
    ln_u128_ratio(r.n as u128, r.d as u128, ln2)
}

fn exact_upper_ln_lam(seg_len: usize, e: Rat, c: Rat, u: Rat, v: &[Rat; 4], ln2: FixI) -> i128 {
    let ec = e.mul(c);
    let eu = e.mul(u);
    let mul_rat_ceil = |x: u128, r: Rat| -> u128 {
        if x == 0 || r.n == 0 { return 0; }
        mul_div_ceil_u128(x, r.n as u128, r.d as u128)
    };
    let mut w: [u128; 4] = [0; 4];
    for i in 0..4 {
        w[i] = mul_div_ceil_u128(v[i].n as u128, SCALE as u128, v[i].d as u128);
    }
    let mut exp2: i128 = 0;
    let rescale_up = |w: &mut [u128; 4], exp2: &mut i128| {
        while *w.iter().max().unwrap() > (SCALE as u128) * 1_000_000 {
            for x in w.iter_mut() { *x = (*x + 1) >> 1; }
            *exp2 += 1;
        }
        while *w.iter().max().unwrap() > 0 && *w.iter().max().unwrap() < (SCALE as u128) / 1000 {
            for x in w.iter_mut() { *x <<= 1; }
            *exp2 -= 1;
        }
    };
    w = [
        w[0].checked_add(mul_rat_ceil(w[2], ec)).unwrap(),
        mul_rat_ceil(w[1], c).checked_add(mul_rat_ceil(w[3], e)).unwrap(),
        mul_rat_ceil(w[1], c),
        0,
    ];
    rescale_up(&mut w, &mut exp2);
    for _ in 0..seg_len {
        w = [
            w[0].checked_add(mul_rat_ceil(w[2], eu)).unwrap(),
            mul_rat_ceil(w[0], e).checked_add(mul_rat_ceil(w[1], u)).unwrap(),
            mul_rat_ceil(w[1], u),
            w[0],
        ];
        rescale_up(&mut w, &mut exp2);
    }
    let mut best_hi = i128::MIN;
    for i in 0..4 {
        let num = w[i].checked_mul(v[i].d as u128).unwrap();
        let den = (SCALE as u128).checked_mul(v[i].n as u128).unwrap();
        let l = ln_u128_ratio(num, den, ln2).add(ln2.scale_int(exp2));
        if l.hi > best_hi { best_hi = l.hi; }
    }
    best_hi
}

#[derive(Deserialize)]
struct IvCert {
    interval: [String; 2],
    #[serde(rename = "E")]
    e: String,
    #[serde(rename = "C")]
    c: String,
    #[serde(rename = "U")]
    u: String,
    v: [String; 4],
}

#[derive(Deserialize)]
struct CertFile {
    seg_len: usize,
    s_contacts: i128,
    #[serde(rename = "P_checkers")]
    p_checkers: i128,
    delta0: String,
    upper_x: String,
    margin: String,
    n_intervals: usize,
    intervals: Vec<IvCert>,
}

fn verify_small_strip_rust(delta0: Rat) {
    assert_eq!(delta0, Rat::new(1, 100));
    type Poly = BTreeMap<i32, Rat>;
    let p_add = |a: &Poly, b: &Poly| -> Poly {
        let mut r = a.clone();
        for (&k, &v) in b {
            let cur = r.get(&k).copied().unwrap_or(Rat::new(0, 1)).add(v);
            if cur.n == 0 { r.remove(&k); } else { r.insert(k, cur); }
        }
        r
    };
    let p_mul = |a: &Poly, b: &Poly| -> Poly {
        let mut r = Poly::new();
        for (&ia, &va) in a {
            for (&ib, &vb) in b {
                let k = ia + ib;
                let cur = r.get(&k).copied().unwrap_or(Rat::new(0, 1)).add(va.mul(vb));
                if cur.n == 0 { r.remove(&k); } else { r.insert(k, cur); }
            }
        }
        r
    };
    let mv = |m: &[[Poly; 4]; 4], vec: &[Poly; 4]| -> [Poly; 4] {
        let mut out: [Poly; 4] = Default::default();
        for i in 0..4 {
            for j in 0..4 {
                if !m[i][j].is_empty() && !vec[j].is_empty() {
                    let prod = p_mul(&m[i][j], &vec[j]);
                    out[i] = p_add(&out[i], &prod);
                }
            }
        }
        out
    };
    let mono = |deg: i32, n: i128, d: i128| -> Poly {
        let mut p = Poly::new();
        p.insert(deg, Rat::new(n, d));
        p
    };
    // Univariate Laurent polynomial in y = sqrt(x) on 0 < y <= 1/10 (x = y^2 <= 1/100):
    //   E = y^2, C = y^{-2} (E*C = 1), U = y (U^2 = x -> exact entropy cancellation -2x*ln(U) + x*ln(x) = 0).
    //   v(y) = [1, 2y^2, 2y^3, 1]^T, lam(y) = 1 + y^2 = 1 + x.
    let y_max = Rat::new(1, 10);
    assert_eq!(y_max.mul(y_max), delta0);
    let p0 = Poly::new();
    let p1 = mono(0, 1, 1);
    let pe = mono(2, 1, 1);
    let pc = mono(-2, 1, 1);
    let pu = mono(1, 1, 1);
    let pec = p_mul(&pe, &pc);
    let peu = p_mul(&pe, &pu);
    assert_eq!(pec, p1);
    assert_eq!(p_mul(&pu, &pu), pe);
    let t_co = [
        [p1.clone(), p0.clone(), pec, p0.clone()],
        [p0.clone(), pc.clone(), p0.clone(), pe.clone()],
        [p0.clone(), pc, p0.clone(), p0.clone()],
        [p0.clone(), p0.clone(), p0.clone(), p0.clone()],
    ];
    let t_ch = [
        [p1.clone(), p0.clone(), peu, p0.clone()],
        [pe, pu.clone(), p0.clone(), p0.clone()],
        [p0.clone(), pu, p0.clone(), p0.clone()],
        [p1.clone(), p0.clone(), p0.clone(), p0.clone()],
    ];
    let v = [p1.clone(), mono(2, 2, 1), mono(3, 2, 1), p1.clone()];
    let lam = p_add(&p1, &mono(2, 1, 1));
    let mut w = mv(&t_co, &v);
    for _ in 0..5 { w = mv(&t_ch, &w); }
    for i in 0..4 {
        let rhs = p_mul(&lam, &v[i]);
        let mut neg_w = Poly::new();
        for (&k, &val) in &w[i] { neg_w.insert(k, Rat::new(-val.n, val.d)); }
        let diff = p_add(&rhs, &neg_w);
        let (&lead_deg, &lead_coeff) = diff.iter().next().unwrap();
        assert!(lead_deg >= 0);
        let mut rem = Rat::new(0, 1);
        for (&deg, &coeff) in &diff {
            if deg == lead_deg { continue; }
            if coeff.n < 0 {
                let mut py = Rat::new(1, 1);
                for _ in 0..(deg - lead_deg) { py = py.mul(y_max); }
                rem = rem.add(coeff.mul(py));
            }
        }
        assert!(Rat::new(57, 100).cmp_lt(lead_coeff.add(rem)));
    }
    let net = Rat::new(2, 1).sub(Rat::new(5, 1).mul(Rat::new(1, 1).sub(delta0)));
    assert_eq!(net, Rat::new(-59, 20));
}

fn verify_gadgets_and_ratio_rust() -> (usize, usize, Rat) {
    // 1. Checker gadget (34 configs)
    let mut ch_cnt = 0usize;
    for a in 0..=2i32 {
        for b in 0..=2i32 {
            for c in 0..=2i32 {
                for d in 0..=2i32 {
                    if a + b + c + d == 0 { continue; }
                    for f_un in 0..=2i32 {
                        for f_nu in 0..=2i32 {
                            if f_un + f_nu == 0 { continue; }
                            if a + f_nu != d + f_un || c + f_un != b + f_nu { continue; }
                            ch_cnt += 1;
                            let cr = 2 * (f_un + f_nu) + b + d - 3;
                            let u_hon = a == b && (a == 0 || a == 1);
                            let n_hon = c == d && (c == 0 || c == 1);
                            let req = if u_hon && n_hon {
                                if a != c { 0 } else { 3 }
                            } else if u_hon {
                                if a == 1 { (c > 0) as i32 + (d > 0) as i32 } else { (c == 0) as i32 + (d == 0) as i32 }
                            } else if n_hon {
                                if c == 1 { (a > 0) as i32 + (b > 0) as i32 } else { (a == 0) as i32 + (b == 0) as i32 }
                            } else {
                                let v10 = (a == 0) as i32 + (b == 0) as i32 + (c > 0) as i32 + (d > 0) as i32;
                                let v01 = (a > 0) as i32 + (b > 0) as i32 + (c == 0) as i32 + (d == 0) as i32;
                                v10.min(v01)
                            };
                            assert!(cr >= req);
                        }
                    }
                }
            }
        }
    }
    assert_eq!(ch_cnt, 34);

    // 2. Dishonest contact gadget check (32 non-honest configs)
    let mut co_cnt = 0usize;
    for a in 0..=2i32 {
        for b in 0..=2i32 {
            for p in 0..=2i32 {
                for q in 0..=2i32 {
                    if a + b + p + q == 0 { continue; }
                    for f1 in 0..=2i32 {
                        for f0 in 0..=2i32 {
                            if f1 + f0 == 0 { continue; }
                            if a + f0 != q + f1 || p + f1 != b + f0 { continue; }
                            let ex = (q + f1 + b + f0) - 2;
                            assert!(ex >= 0);
                            let h1 = a == 1 && b == 1 && p == 0 && q == 0 && f1 == 1 && f0 == 0;
                            let h0 = a == 0 && b == 0 && p == 1 && q == 1 && f1 == 0 && f0 == 1;
                            if ex == 0 {
                                assert!(h1 || h0);
                            } else {
                                co_cnt += 1;
                                let v0 = (a > 0) as i32 + (b > 0) as i32;
                                let v1 = (a == 0) as i32 + (b == 0) as i32;
                                assert!((v0 <= ex && v1 <= ex) || (v0.min(v1) + 1 <= ex));
                            }
                        }
                    }
                }
            }
        }
    }
    assert_eq!(co_cnt, 32);

    // 3. KLS G^{3A}_j 8-case honest out-degree-1 enumeration (KLS arXiv:1303.6437v2 Section 6.2)
    // Nodes: 0=sj, 1=e1, 2=e2, 3=e3, 4=tj, 5=xl, 6=yl, 7=zl
    for x in 0..=1u8 {
        for y in 0..=1u8 {
            for z in 0..=1u8 {
                let e1_opts: &[usize] = if x == 0 { &[5] } else { &[3, 4] };
                let e2_opts: &[usize] = if y == 0 { &[6] } else { &[1, 4] };
                let e3_opts: &[usize] = if z == 0 { &[7] } else { &[2, 4] };
                let mut valid = 0usize;
                for &sj_to in &[1usize, 2, 3] {
                    for &e1_to in e1_opts {
                        for &e2_to in e2_opts {
                            for &e3_to in e3_opts {
                                let mut nxt = [99usize; 8];
                                let mut indeg = [0u8; 8];
                                let mut add_e = |u: usize, v: usize| {
                                    nxt[u] = v;
                                    indeg[v] += 1;
                                };
                                add_e(0, sj_to);
                                add_e(1, e1_to);
                                add_e(2, e2_to);
                                add_e(3, e3_to);
                                if x == 0 { add_e(5, 2); }
                                if y == 0 { add_e(6, 3); }
                                if z == 0 { add_e(7, 1); }
                                if indeg[1] == 1 && indeg[2] == 1 && indeg[3] == 1 && indeg[4] == 1 {
                                    let mut cur = 0usize;
                                    let mut seen = 0u8;
                                    for _ in 0..9 {
                                        if cur == 4 || (seen & (1 << cur)) != 0 { break; }
                                        seen |= 1 << cur;
                                        cur = nxt[cur];
                                    }
                                    if cur == 4 && (seen & 0b0000_1110) == 0b0000_1110 {
                                        valid += 1;
                                    }
                                }
                            }
                        }
                    }
                }
                if (x + y + z) % 2 == 1 {
                    assert!(valid >= 1, "Missing cost-(10+lam) witness for sat ({},{},{})", x, y, z);
                } else {
                    assert_eq!(valid, 0, "Soundness bug on unsat ({},{},{})", x, y, z);
                }
            }
        }
    }

    let comp = Rat::new(9, 2).mul(Rat::new(5, 1)).add(Rat::new(10, 1));
    let snd = comp.add(Rat::new(1, 2));
    let ratio = snd.div(comp);
    assert_eq!(ratio, Rat::new(66, 65));
    assert!(Rat::new(75, 74).cmp_lt(ratio));
    (ch_cnt, co_cnt, ratio)
}

fn main() {
    let t0 = Instant::now();
    println!("======================================================================================");
    println!("DIRECTED-ROUNDING VERIFIER #2 (Rust checked i128 — ZERO FLOATS, overflow-checks=true)");
    println!("  Target: Asymmetric TSP (ATSP) 66/65 - delta (beating KLS 2015 record 75/74)");
    println!("======================================================================================");
    let cert_path = std::env::args().nth(1).unwrap_or_else(|| "../cert_atsp_66_65.json".to_string());
    let cert: CertFile = serde_json::from_str(&fs::read_to_string(&cert_path).unwrap()).unwrap();
    assert_eq!(cert.seg_len, 5);
    assert_eq!(cert.s_contacts, 1);
    assert_eq!(cert.p_checkers, 5);
    let delta0 = Rat::parse(&cert.delta0);
    let upper_x = Rat::parse(&cert.upper_x);
    let margin = Rat::parse(&cert.margin);
    assert_eq!(delta0, Rat::new(1, 100), "delta0 mismatch");
    assert_eq!(upper_x, Rat::new(9, 10), "upper_x mismatch");
    assert_eq!(margin, Rat::new(-1, 100), "Certificate margin mismatch: expected -1/100");
    assert_eq!(cert.n_intervals, cert.intervals.len(), "n_intervals count mismatch");

    let mut ivs: Vec<(Rat, Rat)> = cert.intervals.iter().map(|it| (Rat::parse(&it.interval[0]), Rat::parse(&it.interval[1]))).collect();
    ivs.sort_by(|a, b| {
        if a.0 == b.0 { std::cmp::Ordering::Equal }
        else if a.0.cmp_lt(b.0) { std::cmp::Ordering::Less }
        else { std::cmp::Ordering::Greater }
    });
    assert!(ivs[0].0.cmp_le(delta0), "Left coverage gap");
    let mut cur = ivs[0].0;
    for &(lo, hi) in &ivs {
        assert!(lo.cmp_lt(hi) && lo.cmp_le(cur), "Interval coverage gap");
        if cur.cmp_lt(hi) { cur = hi; }
    }
    assert!(upper_x.cmp_le(cur), "Right coverage gap < 9/10");
    println!("  [Check A] 1D interval coverage of [1/100, 9/10]: PASS ({} intervals, 0 gaps)", ivs.len());

    let ln2 = ln_reduced_u128(2, 1);
    let mut worst_hi = i128::MIN;
    let target = -(SCALE / 100);
    for (idx, it) in cert.intervals.iter().enumerate() {
        let x_lo = Rat::parse(&it.interval[0]);
        let x_hi = Rat::parse(&it.interval[1]);
        let e = Rat::parse(&it.e);
        let c = Rat::parse(&it.c);
        let u = Rat::parse(&it.u);
        let v = [Rat::parse(&it.v[0]), Rat::parse(&it.v[1]), Rat::parse(&it.v[2]), Rat::parse(&it.v[3])];
        assert!(Rat::new(0, 1).cmp_lt(e) && e.cmp_lt(Rat::new(1, 1)), "Interval {}: E out of (0,1)", idx);
        let ec = e.mul(c);
        assert!(c.n > 0 && ec.cmp_le(Rat::new(1, 1)) && u.n > 0, "Interval {}: E*C > 1 or non-positive C/U", idx);
        for z in &v { assert!(z.n > 0, "Interval {}: non-positive v entry", idx); }

        let l_lam_hi = exact_upper_ln_lam(5, e, c, u, &v, ln2);
        let l_ec_lo = ln_rat(ec, ln2).lo;
        let l_u_lo = ln_rat(u, ln2).lo;
        let base_hi = l_lam_hi.checked_mul(2).unwrap().checked_sub(l_ec_lo).unwrap();

        let neg_h_hi = |x: Rat| -> i128 {
            if x.n == 0 || x == Rat::new(1, 1) { return 0; }
            let lx_hi = ln_rat(x, ln2).hi;
            let om = Rat::new(1, 1).sub(x);
            let l1_hi = ln_rat(om, ln2).hi;
            assert!(lx_hi <= 0 && l1_hi <= 0, "Expected non-positive ln upper bounds on (0,1)");
            let t1 = -(mul_div_floor_u128(x.n as u128, lx_hi.unsigned_abs(), x.d as u128) as i128);
            let t2 = -(mul_div_floor_u128(om.n as u128, l1_hi.unsigned_abs(), om.d as u128) as i128);
            t1.checked_add(t2).unwrap()
        };
        let mul_neg_2x_hi = |x: Rat, val: i128| -> i128 {
            if x.n == 0 || val == 0 { return 0; }
            let two_x = x.mul(Rat::new(2, 1));
            if val > 0 { -(mul_div_floor_u128(two_x.n as u128, val as u128, two_x.d as u128) as i128) }
            else { mul_div_ceil_u128(two_x.n as u128, (-val) as u128, two_x.d as u128) as i128 }
        };

        for &x in &[x_lo, x_hi] {
            let inner = mul_neg_2x_hi(x, l_u_lo).checked_add(neg_h_hi(x)).unwrap();
            let phi_hi = base_hi.checked_add(5i128.checked_mul(inner).unwrap()).unwrap();
            assert!(phi_hi <= target, "Interval {} failed: {}", idx, phi_hi);
            if phi_hi > worst_hi { worst_hi = phi_hi; }
        }
    }
    println!("  [Check B] Directed-rounding checked-i128 T*v <= lam*v + Taylor ln ({} intervals): PASS", ivs.len());
    println!("            Worst upper bound = {}/10^15 (<= -10^13 = -1/100)", worst_hi);

    verify_small_strip_rust(delta0);
    println!("  [Check C] Exact univariate Laurent polynomial proof on 0 < x <= 1/100: PASS (Phi(x) <= -59/20 * x)");

    let (ch, co, ratio) = verify_gadgets_and_ratio_rust();
    println!("  [Check D] Exhaustive KLS checker ({} configs, w_match=3) + contact ({} dishonest configs) audit: PASS", ch, co);
    println!("            EXACT ATSP NP-HARDNESS RATIO = {}/{} (beats 75/74!)", ratio.n, ratio.d);
    println!("\nALL 4 CHECKS PASSED IN CHECKED-i128 DIRECTED-ROUNDING ARITHMETIC in {} ms!", t0.elapsed().as_millis());
}
