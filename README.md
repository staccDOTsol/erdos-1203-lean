> **Support independent research (one-time or monthly):** [Sponsor on GitHub Sponsors](https://github.com/sponsors/staccDOTsol)

# Erdos Problem #1203: Uniform Lower Bound `F(n) > 1.38401` (Lean 4)

Standalone zero-Mathlib Lean 4 (`v4.37.1`, `import Init` only) formalization of an elementary uniform lower bound for Erdos Problem #1203:

```
w(k) = log(log k) / log k
F(n) = sup_{k >= 3} omega(n + k) * w(k)
```

where `omega(m)` counts the number of distinct prime divisors of `m`.

## Honest scope note

The main open conjecture of Erdos Problem #1203 (`F(n) -> infinity` as `n -> infinity`) **remains open**. This repository establishes an elementary uniform lower bound holding for every natural number `n`, tightening the catalogue's stated `F(n) >= 1 - o(1)` to:

- **Improved bound (`Erdos1203Analytic.lean`, `r = 9`, skipping `k = 3`):**
  `F(n) >= 9 * w(P9 + 3) = 1.384012740186009516... > 138401 / 100000 = 1.38401 > 27 / 20`
  where `P9 = 2*3*5*7*11*13*17*19*23 = 223092870` and `P9 + 3 = 223092873`.
- **Original `P16 + 2` bound (`Erdos1203.lean` + `Erdos1203Analytic.lean`, `r = 16`):**
  `F(n) >= 16 * w(P16 + 2) = 1.355022941886927603... > 135502 / 100000 > 27 / 20`
  where `P16 = 32589158477190044730` and `P16 + 2 = 32589158477190044732`.

Because Lean 4's core library (`import Init`) does not contain `Real`, `Erdos1203Analytic.lean` uses an explicit `LogExpModel` structure parameter (NOT a Lean `axiom`) over any ordered field `alpha` with `exp` and `ln` satisfying standard elementary laws (`exp 0 = 1`, `exp (x + y) = exp x * exp y`, `0 < exp x`, `ln (exp x) = x`, `exp (ln x) = x` for `x > 0`, `1 + x < exp x` for `x != 0`, and the standard `2 * atanh` power-series lower and upper bounds for `ln (p / q)` with `p > q > 0`). It is not yet instantiated with Mathlib's `Real`.

## Why `r = 9, k_min = 4` beats `r = 16, k_min = 3`

For any `n : Nat`, let `k0` be the unique integer in `{1, ..., P_r}` with `P_r | (n + k0)`. Shifting `k0 in {1, 2, 3}` to `k = k0 + P_r` avoids `k = 3` (where `w(3) = 0.085606` bottlenecks) and keeps `4 <= k <= P_r + 3` inside `sup_{k >= 3}`. Since `w(4) = 0.235617` is `2.75x` larger than `w(3)`, the optimal primorial drops from `r = 16` (`1.3550229418...`) to `r = 9` (`1.384012740186...`, `+0.02899`).

## Contents

- `Erdos1203.lean` (225 lines): Arithmetic core for `P16` (`uniform_lower_bound_core`, `P16_dvd_omega_ge_16`, `uniform_lower_bound_omega`).
- `Erdos1203Analytic.lean` (1,524 lines): Standalone real-analysis proof with zero calculus (monotonicity of `w` from `ln t < t - 1`), exact kernel-checked `QNat` rational certificates for `ln 2`, `ln 3`, `ln 4`, `w 3`, `w 4`, `15 < e^e < 16`, `P16 + 2`, and `P9 + 3`, plus the full combined theorem `P9_uniform_lower_bound_full`.
- `Erdos1203Liminf.lean` (1,210 lines): Two-shift smooth-pair liminf extension pushing past `1.485` (`P4 = 210`, 7-smooth pairs) and `1.522` (`P6 = 30030`, 13-smooth pairs) using only `ln 2` and `ln 3` (`432 = 2^4 * 3^3 >= 425`, `62208 = 2^8 * 3^5 >= 60063`). Both `LogExpModel` and the Stormer/Lehmer smooth-pair finiteness hypotheses are explicit theorem parameters (not Lean `axiom`s). Via OEIS `A002071`/`A002072` (Lehmer 1964):
  - 7-smooth (`P4 = 210`): `A002071(4) = 23` pairs, largest `(4374, 4375)`, so `U = 4375` gives `F(n) > 1.485` for all `n >= 210 * 4375 = 918750`.
  - 13-smooth (`P6 = 30030`): `A002071(6) = 68` pairs, largest `(123200, 123201)`, so `U = 123201` gives `F(n) > 1.522` for all `n >= 30030 * 123201 = 3699726030`.
  - Note on uniform optimality: for `n = 0`, `F(0) = sup_{k >= 3} omega(k) * w(k) = 9 * w(P9) = 1.384012740827...`, so the unconditional uniform lower bound `9 * w(P9 + 3) = 1.384012740186...` is within `6.4e-10` of the exact `n = 0` ceiling.
  - (Minor cosmetic nit in `Erdos1203Liminf.lean`: 4 blanked docstrings at lines 764, 810, 876, 898; zero effect on proofs.)
- `optimize_1203.py`: Exact `Decimal`/`Fraction` script analyzing the `k_min = 3` primorial family and strategies (A)-(F).
- `SHA256SUMS.txt`: Checksums for all files.
- `LICENSE`: MIT license.

## Verification

Tested with Lean `v4.37.1` (`import Init` only, zero Mathlib, zero `sorry`, zero `native_decide`, zero `axiom` declarations):

```sh
lean -DautoImplicit=false Erdos1203.lean
lean -DautoImplicit=false Erdos1203Analytic.lean
lean -DautoImplicit=false Erdos1203Liminf.lean
python3 optimize_1203.py
sha256sum -c SHA256SUMS.txt
```

Axioms reported by `#print axioms`:
- `Erdos1203Analytic.P16_uniform_analytic`, `sixteen_w_P16_add_2_gt_135502`, `sixteen_w_P16_add_2_gt_27_20`, `P9_uniform_analytic`: `[propext]`
- `Erdos1203Analytic.P9_uniform_omega`, `P9_uniform_lower_bound_full`: `[propext, Classical.choice, Quot.sound]`
- `Erdos1203.uniform_lower_bound_core`, `P16_dvd_omega_ge_16`, `uniform_lower_bound_omega`: `[propext, Classical.choice, Quot.sound]`
- `Erdos1203Liminf.five_w_432_gt_1485`, `seven_w_62208_gt_1522`, `five_w_6_gt_1485`, `seven_w_4_gt_1522`, `P4_liminf_bound_of_no_7smooth_pair`, `P6_liminf_bound_of_no_13smooth_pair`: `[propext, Classical.choice, Quot.sound]`

## Author

Jarett Dunn (@staccoverflow)
