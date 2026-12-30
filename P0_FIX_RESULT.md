# Erdős #1203 P0 backfill

**Local verification passed on 2026-12-30.** The command `python3 -I -B ci/verify.py` exited 0 on macOS arm64 with Lean 4.37.1 (`6be762c4573d467cf3159beda61a8e74cc269a36`) and Python 3.14.8. The base revision is `21b721e66a625eca78b33df98cee1784812216b1`. [SHA256SUMS.txt](SHA256SUMS.txt) identifies the local files. No external push or hosted workflow run.

## Evidence

The workflow, toolchain pin and verifier match the supplied templates byte for byte. The gate checks the complete manifest before and after execution, builds fresh modules with warnings fatal and auto-implicit parameters disabled, and checks exact theorem names and transitive dependencies. The [reviewed contract](ci/contract.json) includes private and generated declarations. An independent probe agreed on all 334 original records.

| Lean module | No axioms | Only `propext` | All three standard axioms | Total |
|---|---:|---:|---:|---:|
| Erdos1203 | 11 | 5 | 17 | 33 |
| Erdos1203Analytic | 99 | 49 | 15 | 163 |
| Erdos1203Liminf | 76 | 5 | 57 | 138 |
| Erdos1203Contract | 0 | 1 | 4 | 5 |
| **Total** | **186** | **60** | **93** | **339** |

The other standard axioms are `Classical.choice` and `Quot.sound`. [Statement checks](Erdos1203Contract.lean) bind the arithmetic predicates, weights, rational embeddings, public hypotheses and endpoints. The P9 construction and analytic lemma require `k ≥ 4`. The combined theorem concludes `k ≥ 3`. The P16 arithmetic and analytic claims are separate. The existing proof bodies are unchanged.

Both companion invocations exited 0 with empty stderr. The default report matched all 2,334 bytes, also reproduced with Python 3.12.14. The 1,073 bytes from `--lean-spec` matched the compiled source region exactly, including the four conditional endpoint checks at 6, 432, 4 and 62208. The JSON saved to an external temporary directory matched its reported SHA-256, `86b7cc9ea65d30cae9ea846fbadae27ca7487b62c4ca171d3a1be783accf2015`. Default execution leaves the checkout untouched.

## Finite results

Integer enclosures use 150 positive series terms at scale `10^140`, with an outward tail bound of one scaled unit per reduced logarithm. The [README](README.md) gives the interval argument, exact domains and comparator definitions. The strict margins over `135502/100000` and `138401/100000` are at least `0.000002941886927603` and `0.000002740186009516`, respectively. Both scores exceed the rational `1355/1000`. The P9 score also exceeds the P16 score.

| Sweep | Observed result |
|---|---|
| A | Over `r = 1…59`, the unique largest tested scores use `r = 16` for start 3 and `r = 9` for start 4. |
| B | 263,949 subsets and 5,080 swaps passed integer product checks. The small primorial cases `r = 1,2` use the left endpoint. |
| C | All 9,919 ordered consecutive partitions of 40 primes into 2–4 positive blocks passed coverage and CRT checks. Counts tying P16 were 1, 23 and 253. |
| D | 1,770 ordered two-block splits per distance, totals 2–60. The largest tested lower score used `(20,1)` for each of `d = 1,2`. Some splits beat the same-total unshifted reference at totals 2–14. The reference scan stops at 39. |
| E | 27 windows of shifts `[3,K+2]`. The largest sampled score used `K = 30000` and incidence sum 76,455. |
| F | Checked `Pᵣ+2` at `r = 100, 1000, 10000, 20000` without inferring a limit. |

## Failure checks and limits

Isolated copies returned nonzero for a tightened P9 floor, a shortened rank scan, a missing partition cut, precision too low to resolve comparisons, a missing distance and an omitted `+2`. The CLI rejected optimized Python, unknown arguments and overwriting a saved result. The gate rejected unlisted and checksum-mismatched files. A separately altered Lean statement check failed compilation.

The finite sweeps compare feasible lower-bound expressions. Global optimality, untested cases, the exact value of `F(0)`, asymptotic limits and divergence remain unresolved here. Neither logarithm model has a real instantiation in the repository. The two liminf theorems still require exclusions of consecutive smooth pairs for every `u ≥ U`. No specific cutoff is certified.
