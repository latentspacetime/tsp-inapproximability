//! Independent Directed-Rounding Checked-i128 Verifier #2 (ZERO FLOATS)
//! for Metric TSP 105/104 - delta AND Graphic TSP 241/240 - delta (tau = 28/3, all-vertex 0-1-0).

use serde::Deserialize;
use std::collections::{BTreeMap, HashSet};
use std::fs;
use std::time::Instant;

const SCALE: i128 = 1_000_000_000_000_000; // 10^15 fixed-point scale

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
        assert!(d != 0, "zero denominator");
        let (n, d) = if d < 0 {
            (n.checked_neg().expect("neg overflow"), d.checked_neg().expect("neg overflow"))
        } else {
            (n, d)
        };
        let g = gcd_u128(n.unsigned_abs(), d.unsigned_abs()) as i128;
        Self { n: n / g, d: d / g }
    }

    fn parse(s: &str) -> Self {
        if let Some((a, b)) = s.split_once('/') {
            let n: i128 = a.trim().parse().expect("bad num");
            let d: i128 = b.trim().parse().expect("bad den");
            Self::new(n, d)
        } else {
            let n: i128 = s.trim().parse().expect("bad int");
            Self::new(n, 1)
        }
    }

    fn add(self, o: Self) -> Self {
        let g = gcd_u128(self.d.unsigned_abs(), o.d.unsigned_abs()) as i128;
        let a = self.n.checked_mul(o.d / g).expect("add mul1");
        let b = o.n.checked_mul(self.d / g).expect("add mul2");
        let num = a.checked_add(b).expect("add sum");
        let den = (self.d / g).checked_mul(o.d).expect("add den");
        Self::new(num, den)
    }

    fn sub(self, o: Self) -> Self {
        self.add(Self { n: o.n.checked_neg().expect("sub neg"), d: o.d })
    }

    fn mul(self, o: Self) -> Self {
        let g1 = gcd_u128(self.n.unsigned_abs(), o.d.unsigned_abs()) as i128;
        let g2 = gcd_u128(o.n.unsigned_abs(), self.d.unsigned_abs()) as i128;
        let num = (self.n / g1).checked_mul(o.n / g2).expect("mul num");
        let den = (self.d / g2).checked_mul(o.d / g1).expect("mul den");
        Self::new(num, den)
    }

    fn div(self, o: Self) -> Self {
        assert!(o.n != 0, "div by zero");
        self.mul(Self::new(o.d, o.n))
    }

    fn cmp_le(self, o: Self) -> bool {
        self.n.checked_mul(o.d).expect("cmp1") <= o.n.checked_mul(self.d).expect("cmp2")
    }

    fn cmp_lt(self, o: Self) -> bool {
        self.n.checked_mul(o.d).expect("cmp1") < o.n.checked_mul(self.d).expect("cmp2")
    }
}

fn mul_div_floor_u128(a: u128, b: u128, c: u128) -> u128 {
    assert!(c > 0);
    let a_lo = a & 0xFFFF_FFFF_FFFF_FFFF;
    let a_hi = a >> 64;
    let b_lo = b & 0xFFFF_FFFF_FFFF_FFFF;
    let b_hi = b >> 64;
    let p0 = a_lo * b_lo;
    let p1 = a_lo * b_hi;
    let p2 = a_hi * b_lo;
    let p3 = a_hi * b_hi;
    let mid = (p0 >> 64) + (p1 & 0xFFFF_FFFF_FFFF_FFFF) + (p2 & 0xFFFF_FFFF_FFFF_FFFF);
    let lo = (p0 & 0xFFFF_FFFF_FFFF_FFFF) | ((mid & 0xFFFF_FFFF_FFFF_FFFF) << 64);
    let hi = p3 + (p1 >> 64) + (p2 >> 64) + (mid >> 64);
    assert!(hi < c, "u256/u128 quotient overflow");
    let mut rem: u128 = hi;
    let mut quot: u128 = 0;
    for bit in (0..128).rev() {
        let top_bit = (rem >> 127) & 1;
        rem = (rem << 1) | ((lo >> bit) & 1);
        if top_bit != 0 || rem >= c {
            rem = rem.wrapping_sub(c);
            quot |= 1u128 << bit;
        }
    }
    quot
}

fn mul_div_ceil_u128(a: u128, b: u128, c: u128) -> u128 {
    assert!(c > 0);
    let a_lo = a & 0xFFFF_FFFF_FFFF_FFFF;
    let a_hi = a >> 64;
    let b_lo = b & 0xFFFF_FFFF_FFFF_FFFF;
    let b_hi = b >> 64;
    let p0 = a_lo * b_lo;
    let p1 = a_lo * b_hi;
    let p2 = a_hi * b_lo;
    let p3 = a_hi * b_hi;
    let mid = (p0 >> 64) + (p1 & 0xFFFF_FFFF_FFFF_FFFF) + (p2 & 0xFFFF_FFFF_FFFF_FFFF);
    let lo0 = (p0 & 0xFFFF_FFFF_FFFF_FFFF) | ((mid & 0xFFFF_FFFF_FFFF_FFFF) << 64);
    let hi0 = p3 + (p1 >> 64) + (p2 >> 64) + (mid >> 64);
    let (lo, carry) = lo0.overflowing_add(c - 1);
    let hi = hi0.checked_add(if carry { 1 } else { 0 }).expect("ceil hi overflow");
    assert!(hi < c, "ceil quotient overflow");
    let mut rem: u128 = hi;
    let mut quot: u128 = 0;
    for bit in (0..128).rev() {
        let top_bit = (rem >> 127) & 1;
        rem = (rem << 1) | ((lo >> bit) & 1);
        if top_bit != 0 || rem >= c {
            rem = rem.wrapping_sub(c);
            quot |= 1u128 << bit;
        }
    }
    quot
}

#[derive(Clone, Copy, Debug)]
struct FixI {
    lo: i128,
    hi: i128,
}

impl FixI {
    fn add(self, o: Self) -> Self {
        Self {
            lo: self.lo.checked_add(o.lo).expect("fix add lo"),
            hi: self.hi.checked_add(o.hi).expect("fix add hi"),
        }
    }
    fn scale_int(self, k: i128) -> Self {
        if k >= 0 {
            Self { lo: self.lo.checked_mul(k).expect("sc lo"), hi: self.hi.checked_mul(k).expect("sc hi") }
        } else {
            Self { lo: self.hi.checked_mul(k).expect("sc lo"), hi: self.lo.checked_mul(k).expect("sc hi") }
        }
    }
}

fn ln_reduced_u128(num: u128, den: u128) -> FixI {
    assert!(
        num.checked_mul(2).expect("2*num") >= den && num <= den.checked_mul(2).expect("2*den"),
        "r out of [1/2, 2]"
    );
    let sign_neg = num < den;
    let t_num = if sign_neg { den - num } else { num - den };
    let t_den = num.checked_add(den).expect("t_den");
    let t_lo = mul_div_floor_u128(t_num, SCALE as u128, t_den);
    let t_hi = mul_div_ceil_u128(t_num, SCALE as u128, t_den);
    let t2_lo = mul_div_floor_u128(t_lo, t_lo, SCALE as u128);
    let t2_hi = mul_div_ceil_u128(t_hi, t_hi, SCALE as u128);

    let mut s_lo: u128 = 0;
    let mut s_hi: u128 = 0;
    let mut p_lo = t_lo;
    let mut p_hi = t_hi;
    for k in 0u128..17 {
        let denom = 2 * k + 1;
        s_lo = s_lo.checked_add(p_lo / denom).expect("s_lo");
        let num_hi = p_hi.checked_add(denom - 1).expect("p_hi");
        s_hi = s_hi.checked_add(num_hi / denom).expect("s_hi");
        p_lo = mul_div_floor_u128(p_lo, t2_lo, SCALE as u128);
        p_hi = mul_div_ceil_u128(p_hi, t2_hi, SCALE as u128);
    }
    let err = (p_hi / 10).checked_add(2).expect("err");
    let mag_lo = s_lo.checked_mul(2).expect("mag_lo");
    let mag_hi = s_hi.checked_mul(2).expect("2*s_hi").checked_add(err).expect("mag_hi");
    assert!(mag_hi <= i128::MAX as u128, "mag_hi fit");
    if sign_neg {
        FixI { lo: -(mag_hi as i128), hi: -(mag_lo as i128) }
    } else {
        FixI { lo: mag_lo as i128, hi: mag_hi as i128 }
    }
}

fn ln_u128_ratio(mut num: u128, mut den: u128, ln2: FixI) -> FixI {
    assert!(num > 0 && den > 0);
    let mut m: i128 = 0;
    while num > den.checked_mul(2).expect("2*den") {
        if num % 2 == 0 {
            num /= 2;
        } else if den <= (u128::MAX >> 2) {
            den <<= 1;
        } else {
            panic!("shift overflow");
        }
        m = m.checked_add(1).expect("m+");
    }
    while num.checked_mul(2).expect("2*num") < den {
        if den % 2 == 0 {
            den /= 2;
        } else if num <= (u128::MAX >> 2) {
            num <<= 1;
        } else {
            panic!("shift overflow");
        }
        m = m.checked_sub(1).expect("m-");
    }
    ln_reduced_u128(num, den).add(ln2.scale_int(m))
}

fn ln_rat(r: Rat, ln2: FixI) -> FixI {
    assert!(r.n > 0 && r.d > 0);
    ln_u128_ratio(r.n as u128, r.d as u128, ln2)
}

fn exact_upper_ln_lam(
    seg_checkers: &[usize],
    is_a: &[bool],
    e: Rat,
    c: Rat,
    ua: Rat,
    ub: Rat,
    v: &[Rat; 4],
    ln2: FixI,
) -> i128 {
    let ec = e.mul(c);
    let eua = e.mul(ua);
    let eub = e.mul(ub);

    let mul_rat_ceil = |x: u128, r: Rat| -> u128 {
        assert!(r.n >= 0 && r.d > 0);
        if x == 0 || r.n == 0 { return 0; }
        mul_div_ceil_u128(x, r.n as u128, r.d as u128)
    };

    let mut w: [u128; 4] = [0; 4];
    for i in 0..4 {
        w[i] = mul_div_ceil_u128(v[i].n as u128, SCALE as u128, v[i].d as u128);
    }
    let mut exp2: i128 = 0;
    let rescale_up = |w: &mut [u128; 4], exp2: &mut i128| {
        let mx = *w.iter().max().unwrap();
        while mx > 0 && *w.iter().max().unwrap() > (SCALE as u128) * 1_000_000 {
            for x in w.iter_mut() { *x = (*x + 1) >> 1; }
            *exp2 += 1;
        }
        while mx > 0 && *w.iter().max().unwrap() < (SCALE as u128) / 1000 {
            for x in w.iter_mut() { *x <<= 1; }
            *exp2 -= 1;
        }
    };

    let mut pos: isize = (is_a.len() as isize) - 1;
    for &c_len in seg_checkers.iter().rev() {
        let nw = [
            w[0].checked_add(mul_rat_ceil(w[2], ec)).expect("co0"),
            mul_rat_ceil(w[1], c).checked_add(mul_rat_ceil(w[3], e)).expect("co1"),
            mul_rat_ceil(w[1], c),
            0u128,
        ];
        w = nw;
        rescale_up(&mut w, &mut exp2);
        for _ in 0..c_len {
            let (u_r, eu_r) = if is_a[pos as usize] { (ua, eua) } else { (ub, eub) };
            // All-vertex 0-1-0: transition 0 -> 1 enters state 2!
            let nw = [
                w[0].checked_add(mul_rat_ceil(w[2], eu_r)).expect("ch0"),
                mul_rat_ceil(w[0], e).checked_add(mul_rat_ceil(w[1], u_r)).expect("ch1"),
                mul_rat_ceil(w[1], u_r),
                w[0],
            ];
            w = nw;
            pos -= 1;
            rescale_up(&mut w, &mut exp2);
        }
    }
    assert_eq!(pos, -1);

    let mut best_ln_hi: i128 = i128::MIN;
    for i in 0..4 {
        let num = w[i].checked_mul(v[i].d as u128).expect("rat num");
        let den = (SCALE as u128).checked_mul(v[i].n as u128).expect("rat den");
        let ln_i = ln_u128_ratio(num, den, ln2).add(ln2.scale_int(exp2));
        if ln_i.hi > best_ln_hi { best_ln_hi = ln_i.hi; }
    }
    best_ln_hi
}

#[derive(Deserialize)]
struct BoxCert {
    #[serde(rename = "box")]
    bounds: [String; 4],
    #[serde(rename = "E")]
    e: String,
    #[serde(rename = "C")]
    c: String,
    #[serde(rename = "UA0")]
    ua0: String,
    #[serde(rename = "UB0")]
    ub0: String,
    #[serde(rename = "UA1")]
    ua1: String,
    #[serde(rename = "UB1")]
    ub1: String,
    v0: [String; 4],
    v1: [String; 4],
}

#[derive(Deserialize)]
struct CertFile {
    seg_checkers: Vec<usize>,
    #[serde(rename = "is_A")]
    is_a: Vec<bool>,
    s_contacts: i128,
    #[serde(rename = "M_half")]
    m_half: i128,
    delta0: String,
    upper_sum: String,
    margin: String,
    n_boxes: usize,
    boxes: Vec<BoxCert>,
}

fn check_quadtree_coverage(boxes_set: &HashSet<[Rat; 4]>, delta0: Rat, upper_sum: Rat) -> usize {
    let mut visited = HashSet::new();
    fn rec(
        a0: Rat, a1: Rat, b0: Rat, b1: Rat, depth: usize,
        boxes_set: &HashSet<[Rat; 4]>, visited: &mut HashSet<[Rat; 4]>,
        delta0: Rat, upper_sum: Rat,
    ) {
        if b1.cmp_le(a0) { return; }
        if a1.add(b1).cmp_le(delta0) { return; }
        if upper_sum.cmp_le(a0.add(b0)) { return; }
        let key = [a0, a1, b0, b1];
        if boxes_set.contains(&key) {
            visited.insert(key);
            return;
        }
        assert!(depth < 12, "Uncovered dyadic box at depth {}", depth);
        let half = Rat::new(1, 2);
        let am = a0.add(a1).mul(half);
        let bm = b0.add(b1).mul(half);
        rec(a0, am, b0, bm, depth + 1, boxes_set, visited, delta0, upper_sum);
        rec(a0, am, bm, b1, depth + 1, boxes_set, visited, delta0, upper_sum);
        rec(am, a1, b0, bm, depth + 1, boxes_set, visited, delta0, upper_sum);
        rec(am, a1, bm, b1, depth + 1, boxes_set, visited, delta0, upper_sum);
    }
    rec(Rat::new(0, 1), Rat::new(1, 1), Rat::new(0, 1), Rat::new(1, 1), 0, boxes_set, &mut visited, delta0, upper_sum);
    assert_eq!(visited.len(), boxes_set.len(), "Quadtree coverage mismatch");
    visited.len()
}

fn verify_small_strip_symbolic_rust(delta0: Rat) {
    assert_eq!(delta0, Rat::new(1, 100));
    type Poly = BTreeMap<(i32, i32), Rat>;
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
        for (&(ix, id), &va) in a {
            for (&(jx, jd), &vb) in b {
                let k = (ix + jx, id + jd);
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
    let mono = |ix: i32, id: i32, n: i128, d: i128| -> Poly {
        let mut p = Poly::new();
        if n != 0 { p.insert((ix, id), Rat::new(n, d)); }
        p
    };
    let p0 = Poly::new();
    let p1 = mono(0, 0, 1, 1);
    let px = mono(1, 0, 1, 1);
    let pe = mono(0, 1, 1, 2);
    let pc = mono(0, -2, 4, 1);
    let pec = p_mul(&pe, &pc);
    let pex = p_mul(&pe, &px);

    let t_co = [
        [p1.clone(), p0.clone(), pec.clone(), p0.clone()],
        [p0.clone(), pc.clone(), p0.clone(), pe.clone()],
        [p0.clone(), pc.clone(), p0.clone(), p0.clone()],
        [p0.clone(), p0.clone(), p0.clone(), p0.clone()],
    ];
    let t_a = [
        [p1.clone(), p0.clone(), pex.clone(), p0.clone()],
        [pe.clone(), px.clone(), p0.clone(), p0.clone()],
        [p0.clone(), px.clone(), p0.clone(), p0.clone()],
        [p1.clone(), p0.clone(), p0.clone(), p0.clone()],
    ];
    let t_b = [
        [p1.clone(), p0.clone(), pe.clone(), p0.clone()],
        [pe.clone(), p1.clone(), p0.clone(), p0.clone()],
        [p0.clone(), p1.clone(), p0.clone(), p0.clone()],
        [p1.clone(), p0.clone(), p0.clone(), p0.clone()],
    ];

    let v: [Poly; 4] = [
        p1.clone(),
        mono(0, 1, 3, 5),
        p_add(&mono(1, 1, 3, 5), &mono(0, 2, 1, 50)),
        p1.clone(),
    ];
    let lam = p_add(&p_add(&p1, &mono(1, 0, 5, 2)), &mono(0, 1, 1, 2));
    let segs: [(usize, Vec<usize>); 2] = [
        (10, vec![0, 1, 8, 9]),
        (9, vec![0, 1, 4, 7, 8]),
    ];
    let pow_d = |k: i32| -> Rat {
        let mut r = Rat::new(1, 1);
        for _ in 0..k { r = r.mul(delta0); }
        r
    };

    for (len, aset) in &segs {
        let mut w = mv(&t_co, &v);
        for j in (0..*len).rev() {
            w = mv(if aset.contains(&j) { &t_a } else { &t_b }, &w);
        }
        for i in 0..4 {
            for (&(ix, id), _) in &w[i] { assert!(ix >= 0 && ix + id >= 0); }
            let rhs = p_mul(&lam, &v[i]);
            let mut neg_w = Poly::new();
            for (&k, &val) in &w[i] { neg_w.insert(k, Rat::new(-val.n, val.d)); }
            let diff = p_add(&rhs, &neg_w);
            let zero = Rat::new(0, 1);
            if i == 0 || i == 3 {
                let c0 = diff.get(&(0, 0)).copied().unwrap_or(zero);
                let cx = diff.get(&(1, 0)).copied().unwrap_or(zero);
                let cd = diff.get(&(0, 1)).copied().unwrap_or(zero);
                let (mut rx, mut rd) = (zero, zero);
                for (&(ix, id), &val) in &diff {
                    if (ix, id) == (0, 0) || (ix, id) == (1, 0) || (ix, id) == (0, 1) { continue; }
                    assert!(ix + id >= 2);
                    if val.n < 0 {
                        let term = val.mul(pow_d(ix + id - 1));
                        if ix >= 1 { rx = rx.add(term); } else { rd = rd.add(term); }
                    }
                }
                assert!(zero.cmp_le(c0) && zero.cmp_lt(cx.add(rx)) && zero.cmp_lt(cd.add(rd)));
            } else if i == 1 {
                let cd = diff.get(&(0, 1)).copied().unwrap_or(zero);
                let mut rem = zero;
                for (&(ix, id), &val) in &diff {
                    if (ix, id) == (0, 1) { continue; }
                    assert!(ix + id >= 2);
                    if val.n < 0 { rem = rem.add(val.mul(pow_d(ix + id - 1))); }
                }
                assert!(zero.cmp_lt(cd.add(rem)));
            } else {
                let cxd = diff.get(&(1, 1)).copied().unwrap_or(zero);
                let cdd = diff.get(&(0, 2)).copied().unwrap_or(zero);
                let (mut rxd, mut rdd) = (zero, zero);
                for (&(ix, id), &val) in &diff {
                    if (ix, id) == (1, 1) || (ix, id) == (0, 2) { continue; }
                    assert!(ix + id >= 3);
                    if val.n < 0 {
                        let term = val.mul(pow_d(ix + id - 2));
                        if ix >= 1 { rxd = rxd.add(term); } else { rdd = rdd.add(term); }
                    }
                }
                assert!(zero.cmp_lt(cxd.add(rxd)) && zero.cmp_lt(cdd.add(rdd)));
            }
        }
    }
    let net = Rat::new(21, 2).sub(Rat::new(14, 1).mul(Rat::new(1, 1).sub(delta0)));
    assert_eq!(net, Rat::new(-84, 25));
}

fn verify_gadget_and_graphic_rust() -> (usize, Rat, Rat, Rat, Rat, usize) {
    let edges: [(usize, usize, bool); 10] = [
        (0, 4, true), (0, 4, true), (1, 5, true), (1, 5, true), (2, 6, true), (2, 7, true),
        (4, 5, false), (5, 6, false), (6, 7, false), (7, 4, false),
    ];
    let mut best: BTreeMap<(usize, usize, usize), i128> = BTreeMap::new();
    let mut best_f1: BTreeMap<(usize, usize, usize), i128> = BTreeMap::new();
    let mut deg = [0usize; 8];
    let mut adj = [0u32; 8];
    let mut count = 0usize;

    fn is_conn(adj: &[u32; 8]) -> bool {
        let mut vis: u32 = 1;
        let mut stack = [0usize; 8];
        let mut sp = 1usize;
        while sp > 0 {
            sp -= 1;
            let u = stack[sp];
            let mut nb = adj[u] & !vis;
            while nb != 0 {
                let v = nb.trailing_zeros() as usize;
                let bit = 1u32 << v;
                vis |= bit;
                nb ^= bit;
                stack[sp] = v;
                sp += 1;
            }
        }
        vis == 0xFF
    }

    fn dfs(
        ei: usize, wt2: i128, all_f1: bool, edges: &[(usize, usize, bool); 10],
        deg: &mut [usize; 8], adj: &mut [u32; 8],
        best: &mut BTreeMap<(usize, usize, usize), i128>,
        best_f1: &mut BTreeMap<(usize, usize, usize), i128>,
        count: &mut usize,
    ) {
        if ei == 10 {
            for v in 4..8 { if deg[v] & 1 != 0 { return; } }
            let o0: &[usize] = if deg[0] & 1 != 0 { &[1] } else { &[0, 2] };
            let o1: &[usize] = if deg[1] & 1 != 0 { &[1] } else { &[0, 2] };
            let o2: &[usize] = if deg[2] & 1 != 0 { &[1] } else { &[0, 2] };
            for &m0 in o0 {
                for &m1 in o1 {
                    for &m2 in o2 {
                        if (deg[3] + m0 + m1 + m2) & 1 != 0 { continue; }
                        let mut a = *adj;
                        if m0 > 0 { a[0] |= 8; a[3] |= 1; }
                        if m1 > 0 { a[1] |= 8; a[3] |= 2; }
                        if m2 > 0 { a[2] |= 8; a[3] |= 4; }
                        if is_conn(&a) {
                            *count += 1;
                            let tot2 = wt2 + (m0 + m1 + m2) as i128;
                            let pat = (m0, m1, m2);
                            best.entry(pat).and_modify(|e| { if tot2 < *e { *e = tot2; } }).or_insert(tot2);
                            if all_f1 {
                                best_f1.entry(pat).and_modify(|e| { if tot2 < *e { *e = tot2; } }).or_insert(tot2);
                            }
                        }
                    }
                }
            }
            return;
        }
        let (u, v, is_f) = edges[ei];
        let lo = if is_f { 1 } else { 0 };
        for m in lo..=2 {
            deg[u] += m; deg[v] += m;
            let (ou, ov) = (adj[u], adj[v]);
            if m > 0 { adj[u] |= 1 << v; adj[v] |= 1 << u; }
            dfs(ei + 1, wt2 + 2 * (m as i128), all_f1 && (!is_f || m == 1), edges, deg, adj, best, best_f1, count);
            deg[u] -= m; deg[v] -= m;
            adj[u] = ou; adj[v] = ov;
        }
    }

    dfs(0, 0, true, &edges, &mut deg, &mut adj, &mut best, &mut best_f1, &mut count);
    assert_eq!(count, 936);
    let sat = [(2, 0, 0), (0, 2, 0), (0, 0, 2), (2, 2, 2)];
    let mut c2 = i128::MIN;
    for p in sat {
        c2 = c2.max(*best.get(&p).expect("missing sat"));
        assert_eq!(*best_f1.get(&p).expect("missing all-forced-1 witness"), 20);
    }
    let mut s2 = i128::MAX;
    for (&(m0, m1, m2), &w2) in &best {
        let k1 = ((m0 == 1) as i128) + ((m1 == 1) as i128) + ((m2 == 1) as i128);
        let k2 = ((m0 == 2) as i128) + ((m1 == 2) as i128) + ((m2 == 2) as i128);
        let pen2 = if k1 == 0 && (k2 % 2 == 0) { 2 } else { 0 };
        s2 = s2.min(w2 - k1 - pen2);
    }
    let c_h = Rat::new(c2, 2);
    let s_h = Rat::new(s2, 2);
    assert_eq!(c_h, Rat::new(10, 1));
    assert_eq!(s_h, Rat::new(10, 1));

    // Check 3-edge-path Graphic TSP lift
    let mut adm = 0usize;
    for m1 in 0..=2usize {
        for m2 in 0..=2usize {
            for m3 in 0..=2usize {
                let da = m1 + m2;
                let db = m2 + m3;
                if da == 0 || (da & 1) != 0 || db == 0 || (db & 1) != 0 { continue; }
                if m1 == 0 && m3 == 0 { continue; }
                adm += 1;
                let cost = m1 + m2 + m3;
                if (m1 & 1) == 1 {
                    assert!((m3 & 1) == 1 && cost >= 3);
                } else {
                    assert!((m3 & 1) == 0 && cost >= 4);
                }
            }
        }
    }
    assert_eq!(adm, 5);

    let tau = Rat::new(28, 3);
    let f = Rat::new(6, 1);
    let m_rat = Rat::new(9, 1).mul(tau).add(Rat::new(2, 1).mul(s_h)).add(Rat::new(1, 1))
        .div(Rat::new(9, 1).mul(tau).add(Rat::new(2, 1).mul(c_h)));
    let g_rat = Rat::new(21, 1).mul(tau).add(Rat::new(2, 1).mul(s_h)).add(Rat::new(4, 1).mul(f)).add(Rat::new(1, 1))
        .div(Rat::new(21, 1).mul(tau).add(Rat::new(2, 1).mul(c_h)).add(Rat::new(4, 1).mul(f)));
    assert_eq!(m_rat, Rat::new(105, 104));
    assert_eq!(g_rat, Rat::new(241, 240));
    (count, c_h, s_h, m_rat, g_rat, adm)
}

fn main() {
    let t0 = Instant::now();
    println!("======================================================================================");
    println!("DIRECTED-ROUNDING VERIFIER #2 (Rust checked i128 — ZERO FLOATS, overflow-checks=true)");
    println!("  Target: Metric TSP 105/104 - delta AND Graphic TSP 241/240 - delta (tau = 28/3)");
    println!("======================================================================================");

    let cert_path = std::env::args().nth(1).unwrap_or_else(|| "../cert_tsp_105_104.json".to_string());
    let text = fs::read_to_string(&cert_path).expect("read cert");
    let cert: CertFile = serde_json::from_str(&text).expect("parse cert");
    assert_eq!(cert.seg_checkers, vec![10, 9, 9]);
    assert_eq!(cert.s_contacts, 3);
    assert_eq!(cert.m_half, 14);
    assert_eq!(cert.is_a.len(), 28, "is_A length mismatch");
    assert_eq!(cert.is_a.iter().filter(|&&b| b).count(), 14, "is_A count mismatch");

    let mut exp_a: Vec<bool> = Vec::with_capacity(28);
    let sets: [&[usize]; 3] = [&[0, 1, 8, 9], &[0, 1, 4, 7, 8], &[0, 1, 4, 7, 8]];
    for (&len, &aset) in cert.seg_checkers.iter().zip(sets.iter()) {
        for j in 0..len { exp_a.push(aset.contains(&j)); }
    }
    assert_eq!(cert.is_a, exp_a, "is_a mismatch");

    let delta0 = Rat::parse(&cert.delta0);
    let upper_sum = Rat::parse(&cert.upper_sum);
    let margin = Rat::parse(&cert.margin);
    assert_eq!(delta0, Rat::new(1, 100), "delta0 mismatch");
    assert_eq!(upper_sum, Rat::new(25, 14), "upper_sum mismatch");
    assert_eq!(margin, Rat::new(-1, 100), "Certificate margin mismatch: expected -1/100");
    assert_eq!(cert.n_boxes, cert.boxes.len(), "n_boxes count mismatch");
    let boxes_set: HashSet<[Rat; 4]> = cert.boxes.iter().map(|b| [
        Rat::parse(&b.bounds[0]), Rat::parse(&b.bounds[1]),
        Rat::parse(&b.bounds[2]), Rat::parse(&b.bounds[3]),
    ]).collect();
    assert_eq!(boxes_set.len(), cert.boxes.len());

    let n_cov = check_quadtree_coverage(&boxes_set, delta0, upper_sum);
    println!("  [Check A] Quadtree coverage of Omega_bulk: PASS ({} boxes, 0 gaps)", n_cov);

    let ln2 = ln_reduced_u128(2, 1);
    let mut worst_phi_hi: i128 = i128::MIN;
    let margin_target: i128 = -(SCALE / 100);

    for (bi, b) in cert.boxes.iter().enumerate() {
        let xa_lo = Rat::parse(&b.bounds[0]);
        let xa_hi = Rat::parse(&b.bounds[1]);
        let xb_lo = Rat::parse(&b.bounds[2]);
        let xb_hi = Rat::parse(&b.bounds[3]);
        let e = Rat::parse(&b.e);
        let c = Rat::parse(&b.c);
        let ua0 = Rat::parse(&b.ua0);
        let ub0 = Rat::parse(&b.ub0);
        let ua1 = Rat::parse(&b.ua1);
        let ub1 = Rat::parse(&b.ub1);
        let v0 = [Rat::parse(&b.v0[0]), Rat::parse(&b.v0[1]), Rat::parse(&b.v0[2]), Rat::parse(&b.v0[3])];
        let v1 = [Rat::parse(&b.v1[0]), Rat::parse(&b.v1[1]), Rat::parse(&b.v1[2]), Rat::parse(&b.v1[3])];

        assert!(Rat::new(0, 1).cmp_lt(e) && e.cmp_lt(Rat::new(1, 1)), "Box {}: E out of (0,1)", bi);
        let e2c = e.mul(e).mul(c);
        assert!(c.n > 0 && e2c.cmp_le(Rat::new(1, 1)), "Box {}: E^2*C > 1 or C <= 0", bi);
        assert!(ua0.n > 0 && ub0.n > 0 && ua1.n > 0 && ub1.n > 0, "Box {}: non-positive U", bi);
        for i in 0..4 { assert!(v0[i].n > 0 && v1[i].n > 0, "Box {}: non-positive v0/v1 entry", bi); }

        let l_lam0_hi = exact_upper_ln_lam(&cert.seg_checkers, &cert.is_a, e, c, ua0, ub0, &v0, ln2);
        let l_lam1_hi = exact_upper_ln_lam(&cert.seg_checkers, &cert.is_a, e, c, ua1, ub1, &v1, ln2);
        let l_e2c_lo = ln_rat(e2c, ln2).lo;
        let l_ca_lo = ln_rat(ua0.mul(ub1), ln2).lo;
        let l_cb_lo = ln_rat(ub0.mul(ua1), ln2).lo;
        let base_hi = l_lam0_hi.checked_add(l_lam1_hi).unwrap()
            .checked_sub(cert.s_contacts.checked_mul(l_e2c_lo).unwrap()).unwrap();

        let neg_h_hi = |x: Rat| -> i128 {
            if x.n == 0 || x == Rat::new(1, 1) { return 0; }
            let lx_hi = ln_rat(x, ln2).hi;
            let one_m = Rat::new(1, 1).sub(x);
            let l1_hi = ln_rat(one_m, ln2).hi;
            assert!(lx_hi <= 0 && l1_hi <= 0);
            let t1_u = mul_div_floor_u128(x.n as u128, lx_hi.unsigned_abs(), x.d as u128);
            let t2_u = mul_div_floor_u128(one_m.n as u128, l1_hi.unsigned_abs(), one_m.d as u128);
            (-(t1_u as i128)).checked_add(-(t2_u as i128)).unwrap()
        };
        let mul_neg_x_hi = |x: Rat, val: i128| -> i128 {
            if x.n == 0 || val == 0 { return 0; }
            if val > 0 { -(mul_div_floor_u128(x.n as u128, val as u128, x.d as u128) as i128) }
            else { mul_div_ceil_u128(x.n as u128, (-val) as u128, x.d as u128) as i128 }
        };

        for &xa in &[xa_lo, xa_hi] {
            for &xb in &[xb_lo, xb_hi] {
                let inner = mul_neg_x_hi(xa, l_ca_lo)
                    .checked_add(mul_neg_x_hi(xb, l_cb_lo)).unwrap()
                    .checked_add(neg_h_hi(xa)).unwrap()
                    .checked_add(neg_h_hi(xb)).unwrap();
                let phi_hi = base_hi.checked_add(cert.m_half.checked_mul(inner).unwrap()).unwrap();
                assert!(phi_hi <= margin_target, "Box {} failed: phi_hi = {}", bi, phi_hi);
                if phi_hi > worst_phi_hi { worst_phi_hi = phi_hi; }
            }
        }
    }
    println!("  [Check B] Directed-rounding checked-i128 T*v <= lam*v + Taylor ln ({} boxes): PASS", n_cov);
    println!("            Worst upper bound = {}/10^15 (<= -10^13 = -1/100)", worst_phi_hi);

    verify_small_strip_symbolic_rust(delta0);
    println!("  [Check C] Exact symbolic Laurent polynomial proof on 0 < xA+xB <= 1/100: PASS (Phi_block <= -84/25*(xA+xB))");

    let (n_tours, c_h, s_h, m_rat, g_rat, adm) = verify_gadget_and_graphic_rust();
    println!("  [Check D] Exhaustive Nagda App D.2 gadget ({} valid tours, c={}/{}, s={}/{}): PASS", n_tours, c_h.n, c_h.d, s_h.n, s_h.d);
    println!("  [Check E] 3-edge-path Graphic TSP lift ({} admissible patterns): PASS", adm);
    println!("            EXACT METRIC TSP RATIO  = {}/{}", m_rat.n, m_rat.d);
    println!("            EXACT GRAPHIC TSP RATIO = {}/{}", g_rat.n, g_rat.d);
    println!("\nALL 5 CHECKS PASSED IN CHECKED-i128 DIRECTED-ROUNDING ARITHMETIC in {} ms!", t0.elapsed().as_millis());
}
