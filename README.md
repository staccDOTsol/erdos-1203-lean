> **Support independent research (one-time or monthly):** [Sponsor on GitHub Sponsors](https://github.com/sponsors/staccDOTsol)

# Erdős #1203 · Uniform lower bounds in Lean 4

**For every natural number `n`, the analytic model gives a witness with score strictly above `138401/100000`.** The underlying arithmetic existence proof uses only Lean core. The analytic results take explicit logarithm and exponential hypotheses. This repository does not establish divergence of `F(n)`, an optimal uniform constant, or an exact value of `F(0)`.

Write `ω(m)` for the number of distinct prime divisors of a positive integer, `Pᵣ` for the product of the first `r` primes, and

```text
w(k) = ln(ln k) / ln k
F(n) = sup over integers k ≥ 3 of ω(n+k) w(k).
```

## What Lean checks

| Module | Quantifiers and conclusion |
|---|---|
| [Arithmetic](Erdos1203.lean) | For each `n : Nat`, `uniform_lower_bound_core` finds `3 ≤ k ≤ P16+2` with `P16 ∣ n+k`. The theorem `uniform_lower_bound_omega` gives a witness with `ω(n+k) ≥ 16`. |
| [Analytic](Erdos1203Analytic.lean) | Given its `LogExpModel`, `P16_uniform_analytic` gives `16 w(k) > 135502/100000` throughout that interval. Here `P16 = 32589158477190044730`. |
| [Analytic](Erdos1203Analytic.lean) | `P9_uniform_omega` gives `4 ≤ k ≤ P9+3` and `ω(n+k) ≥ 9` for each `n`. Under the model, `P9_uniform_analytic` gives `9 w(k) > 138401/100000` on this interval. The combined `P9_uniform_lower_bound_full` states the weighted witness with the weaker lower endpoint `3 ≤ k`. Here `P9 = 223092870`. |
| [Liminf](Erdos1203Liminf.lean) | Given its own `LogExpModel` and the smooth-pair exclusion below, `P4_liminf_bound_of_no_7smooth_pair` gives a witness in `[6,425]` above `1485/1000` for every `n ≥ 210 U`. The theorem `P6_liminf_bound_of_no_13smooth_pair` gives one in `[4,60063]` above `1522/1000` for every `n ≥ 30030 U`. |

The two models specify ordered arithmetic, exponential and logarithm laws, and rational bounds from the series for `2 atanh(t)`. Their fields differ. Neither model has a Lean instantiation with the reals here. The conclusions in Lean are about witnesses and inequalities, with the supremum interpretation external to the formalization.

For smoothness bound `b = 7` or `13`, the additional premise is that **for every `u ≥ U`**, at least one of `u, u+1` has a prime divisor greater than `b`. The example cutoffs `U = 4375` and `U = 123201` would give thresholds `918750` and `3699726030`, respectively, **if** the corresponding premises hold. The gate leaves both exclusions unproved.

## Finite comparisons

[optimize_1203.py](optimize_1203.py) compares lower-bound expressions. A feasible construction gives no upper bound on `F(n)`. For a modulus `M` and start `a ≥ 3`, take `k = a + ((−n−a) mod M)`. It lies in `[a,a+M−1]`. Since `w` increases up to `exp(e)` and then decreases, the smaller endpoint weight gives a lower bound on that entire interval. Denote it by `L(a,M)`.

| Check | Actual coverage and interpretation |
|---|---|
| A | All `r = 1…59` for each of `a = 3, 4`. The largest tested `r L(a,Pᵣ)` occurs at 16 and 9 respectively. Dropping the small weight at 3 changes both endpoints. |
| B | Minimum integer products over 263,949 nonempty subsets of sizes 1…8 from the first 20 primes. Also 5,080 single replacements, each of the first `r` primes by each of the next 40 for `r = 9,12,16,20,30,40`. At `r = 1,2`, the primorial score already reaches the cap `r w(3)`. No decreasing-weight assumption is applied to these small products. |
| C | All ordered splits of the first 40 primes into 2, 3 or 4 nonempty consecutive blocks, by choosing cuts among 39 gaps. The 39, 741 and 9,139 splits score `maxⱼ rⱼ L(3,Mⱼ)` for block sizes and products `rⱼ,Mⱼ`. Each block's worst endpoint requires its own residue `−3` or `−2`. The script constructs and checks simultaneous CRT residues. Exactly 277 splits tie the P16 score. Arbitrary groupings are outside this sweep. |
| D | Two ordered consecutive blocks of sizes `a,b ≥ 1`, `s = a+b = 2…60`, at distances `d = 1,2`. For each distance the script checks 1,770 CRT residues and scores `max(a L(3,Pₛ), b L(3+d,Pₛ))`. Each individual lower bound holds for every admissible common shift. Their maximum need not be the exact worst case. For both distances some splits exceed the unshifted same-total reference at every `s = 2…14`. The separate reference scan is `s = 1…39`. |
| E | For the 27 lengths in `WINDOWS` from 3 to 30,000, every prime `p ≤ K` divides at least `⌊K/p⌋` numbers among `n+3,…,n+K+2`. The average gives the score `(Σ ⌊K/p⌋ / K) L(3,K)`. |
| F | Four additional values of `r L(3,Pᵣ)` at `100, 1000, 10000, 20000`, with right endpoint `Pᵣ+2`. No limit follows from these samples. |

All decisions use integers and outward enclosures. After removing a power of two, the log argument `y` lies in `[1,2]`. For `t = (y−1)/(y+1) ≤ 1/3`, sum `2 t^j / j` for odd `j = 1…299`. Bounding the remaining denominators below by 301 gives a geometric tail at most `9/(4·301·3^301)`. Each product and quotient rounds outward at scale `10^140`. The second logarithm uses monotonicity, and division pairs opposite endpoints of positive intervals. Only identical expressions count as ties. Overlap in a required strict comparison fails the run.

## Verification

From the checkout root with Lean 4.37.1 and Python 3.10 or newer, run

```sh
python3 -I -B ci/verify.py
```

The [gate](ci/verify.py) checks the complete manifest before and after execution. It compiles the three `import Init` modules and [independent statement checks](Erdos1203Contract.lean) in a fresh directory with warnings fatal and auto-implicit parameters disabled. It compares every theorem name and exact transitive axiom set with the [reviewed contract](ci/contract.json). The companion must match the complete expected output and emit an identical Lean block for the six analytic endpoint checks. Both invocations require exit zero and empty stderr.

The standalone command prints its finite results without writing into the checkout. To keep the JSON, run

```sh
out=$(mktemp -d)
python3 -I -B optimize_1203.py --output-dir "$out"
shasum -a 256 "$out/optimize_1203_result.json"
```

The reported digest covers the JSON bytes. Divide interval endpoints and margins by `scale`. The signs `−1, 0, +1` compare the sampled score with `16 w(P16+2)` or `9 w(P9+3)`. The separate `>1.355` field compares with the rational `1355/1000`. The script refuses to overwrite an existing result.

Jarett Dunn (@staccoverflow) · [MIT license](LICENSE)
