# TSP Bundle Negative Trap and Mutation Matrix (22 Traps + 2 Clean Controls)

**Overall Result:** `ALL 22 TRAPS REJECTED WITH EXPECTED DIAGNOSTICS + 2/2 CLEAN CONTROLS PASSED`

| Case | Trap Class | Mutation | Primary (`Python -I -O` / `Lean 4`) rc | Primary Diagnostic | Secondary (`Rust`) rc | Secondary Diagnostic | Verdict |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `CONTROL_105_clean` | Clean Control | Unmodified certificate (expected PASS) | `0` | `ALL 5 CHECKS PASSED 100% IN EXACT RATIONAL ARITHMETIC in 1414 ms!` | `0` | `ALL 5 CHECKS PASSED IN CHECKED-i128 DIRECTED-ROUNDING ARITHMETIC in 30 ms!` | **PASS** |
| `CONTROL_66_clean` | Clean Control | Unmodified certificate (expected PASS) | `0` | `ALL 4 CHECKS PASSED 100% IN EXACT RATIONAL ARITHMETIC in 10 ms!` | `0` | `ALL 4 CHECKS PASSED IN CHECKED-i128 DIRECTED-ROUNDING ARITHMETIC in 1 ms!` | **PASS** |
| `T1_drop_box` | Claim-Binding/Coverage | Drop box 0 (quadtree coverage gap) | `1` | `RuntimeError: VERIFICATION FAILED: Uncovered dyadic box at depth 12: (Fraction(7, 8), Frac` | `101` | `thread 'main' (325444131) panicked at src/bin/verify_tsp_105_104.rs:350:9:` | **REJECTED (OK)** |
| `T2_corrupt_UA0` | Arithmetic-Soundness | Corrupt box 10 UA0 = 99/1 (Phi > -1/100) | `1` | `RuntimeError: VERIFICATION FAILED: Box 10 corner (1/2,7/8) failed: phi_hi > -1/100` | `101` | `Box 10 failed: phi_hi = 24942392714673042` | **REJECTED (OK)** |
| `T3_violate_E2C` | Claim-Binding/Schema | Set box 0 E=9/10, C=2/1 (E^2*C > 1) | `1` | `RuntimeError: VERIFICATION FAILED: Box 0: E^2*C > 1` | `101` | `assertion failed: c.n > 0 && e2c.cmp_le(Rat::new(1, 1))` | **REJECTED (OK)** |
| `T4_zero_v0` | Claim-Binding/Schema | Set box 0 v0[0] = 0/1 (non-positive PF vector) | `1` | `RuntimeError: VERIFICATION FAILED: Box 0: bad v` | `101` | `assertion failed: v0[i].n > 0 && v1[i].n > 0` | **REJECTED (OK)** |
| `T5_swap_isA` | Claim-Binding/Schema | Flip is_A[0] (stratum mismatch) | `1` | `RuntimeError: VERIFICATION FAILED: is_A mismatch against exact two-stratum spec` | `101` | `assertion `left == right` failed` | **REJECTED (OK)** |
| `T6_shift_boundary` | Claim-Binding/Coverage | Shrink box 0 xa_lo from 7/8 to 15/16 (gap) | `1` | `RuntimeError: VERIFICATION FAILED: Uncovered dyadic box at depth 12: (Fraction(7, 8), Frac` | `101` | `thread 'main' (325444172) panicked at src/bin/verify_tsp_105_104.rs:350:9:` | **REJECTED (OK)** |
| `T7_near_margin` | Arithmetic-Soundness | Set tightest box 27 v0[1]=51/50 (phi_hi ~ -0.0082 > -1/100) | `1` | `RuntimeError: VERIFICATION FAILED: Box 27 corner (1/2,1/2) failed: phi_hi > -1/100` | `101` | `Box 27 failed: phi_hi = -8243311389506` | **REJECTED (OK)** |
| `A1_drop_interval` | Claim-Binding/Coverage | Drop interval 4 (1D coverage gap) | `1` | `RuntimeError: VERIFICATION FAILED: Gap between 1/8 and 1/4` | `101` | `assertion failed: lo.cmp_lt(hi) && lo.cmp_le(cur)` | **REJECTED (OK)** |
| `A2_violate_EC` | Claim-Binding/Schema | Set interval 0 E=1/2, C=3/1 (E*C > 1) | `1` | `RuntimeError: VERIFICATION FAILED: Interval 0: bad E,C` | `101` | `assertion failed: c.n > 0 && ec.cmp_le(Rat::new(1, 1)) && u.n > 0` | **REJECTED (OK)** |
| `A3_corrupt_U` | Arithmetic-Soundness | Set interval 5 U = 50/1 (Phi > -1/100) | `1` | `RuntimeError: VERIFICATION FAILED: Interval 5 endpoint 1/4 failed` | `101` | `Interval 5 failed: 32067534107900948` | **REJECTED (OK)** |
| `A4_zero_v` | Claim-Binding/Schema | Set interval 2 v[1] = 0/1 (non-positive PF vector) | `1` | `RuntimeError: VERIFICATION FAILED: Interval 2: bad U,v` | `101` | `assertion failed: z.n > 0` | **REJECTED (OK)** |
| `A5_right_gap` | Claim-Binding/Coverage | Shrink last interval right endpoint to 7/8 < 9/10 | `1` | `RuntimeError: VERIFICATION FAILED: Gap at right: 7/8 < 9/10` | `101` | `assertion failed: upper_x.cmp_le(cur)` | **REJECTED (OK)** |
| `L1_mut_atsp_strip` | Arithmetic-Soundness | Mutate ATSP Laurent v1: 2y^2 -> 20y^2 | `1` | `RuntimeError: VERIFICATION FAILED: Small strip row 0 margin <= 57/100` | — | `N/A` | **REJECTED (OK)** |
| `L2_mut_g3a_arc` | Arithmetic-Soundness | Drop KLS G^{3A}_j arc zl->e1 | `1` | `RuntimeError: VERIFICATION FAILED: Missing cost-(10+lam) witness for sat (0, 1, 0)!` | — | `N/A` | **REJECTED (OK)** |
| `L4_mut_loose_honesty` | Arithmetic-Soundness | Mutate ATSP checker to KLS loose honesty at w_match=3 | `1` | `RuntimeError: VERIFICATION FAILED: Checker soundness failed: cr=2 < req=3` | — | `N/A` | **REJECTED (OK)** |
| `L5_mut_wmatch4` | Arithmetic-Soundness | Mutate ATSP checker to w_match=4 (fails on honest (1,1)) | `1` | `RuntimeError: VERIFICATION FAILED: Checker soundness failed: cr=3 < req=4` | — | `N/A` | **REJECTED (OK)** |
| `L6_mut_nagda_gadget` | Arithmetic-Soundness | Drop one Nagda gadget unforced edge | `1` | `RuntimeError: VERIFICATION FAILED: Expected 936 labeled tours, got 264` | — | `N/A` | **REJECTED (OK)** |
| `L8_mut_automaton_state2` | Arithmetic-Soundness | Remove Lever 1A state-2 forcing (w[2]->w[1]) | `1` | `RuntimeError: VERIFICATION FAILED: Box 2 corner (3/4,3/4) failed: phi_hi > -1/100` | — | `N/A` | **REJECTED (OK)** |
| `L3_lean_kernel_box27` | Arithmetic-Soundness | Lean kernel rejects Metric box 27 v0[1]=51/50 | `1` | `<stdin>:4:52: error: tactic 'decide' proved that the proposition` | — | `N/A` | **REJECTED (OK)** |
| `L7_lean_kernel_atsp5` | Arithmetic-Soundness | Lean kernel rejects ATSP interval 5 U=50/1 | `1` | `<stdin>:4:50: error: tactic 'decide' proved that the proposition` | — | `N/A` | **REJECTED (OK)** |
| `LM1_lean_mathlib_tighten_105` | Arithmetic-Soundness | Lean Mathlib rejects tightened Metric ratio 105/104 -> 104/103 | `1` | `<stdin>:2:60: error: unsolved goals` | — | `N/A` | **REJECTED (OK)** |
| `LM2_lean_mathlib_graphic_241` | Arithmetic-Soundness | Lean Mathlib rejects tightened Graphic ratio 241/240 -> 240/239 | `1` | `<stdin>:2:68: error: unsolved goals` | — | `N/A` | **REJECTED (OK)** |
