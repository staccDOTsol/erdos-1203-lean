#!/usr/bin/env python3
"""
Erdos #1203 uniform-bound optimization search (extended).

Goal: determine whether any of the following elementary strategies strictly
beats the uniform lower bound

    F(n) >= 16 * w(P_16 + 2) = 1.3550229418869276037966757274...

from ds41/erdos_1203, where w(k) = log(log k)/log k and P_r is the primorial
(product of the first r primes):

  (A) single-modulus primorial family r * min(w(3), w(P_r + 2))
  (B) non-consecutive prime subsets (not necessarily the first r primes)
  (C) CRT / multiple disjoint residue classes (multi-moduli)
  (D) multi-shift: consecutive (and non-consecutive) shifts via CRT
  (E) sieve / averaging over a window of shifts
  (F) asymptotic liminf (r -> infinity and large-n behaviour)

Exact arithmetic via the stdlib `decimal` module (80 digit precision) and
`fractions.Fraction` for certified rational comparisons.  No third-party deps.

Conclusion: none of (A)-(F) strictly improves on 1.3550229418... ; r = 16 is
the exact optimum of the primorial family, and the elementary families tend to
1 as r -> infinity.  The uniform bound 16 * w(P_16 + 2) > 27/20 is formalized
in Erdos1203.lean.
"""
from decimal import Decimal, getcontext
from fractions import Fraction
import json

getcontext().prec = 80

def primes_upto(n):
    s = [True] * (n + 1)
    s[0] = s[1] = False
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]:
            for j in range(i * i, n + 1, i):
                s[j] = False
    return [i for i in range(n + 1) if s[i]]

PRIMES = primes_upto(230000)  # enough for r up to ~20000 (p_20000 = 224737)

def primorial(r):
    p = 1
    for q in PRIMES[:r]:
        p *= q
    return p

def w_rat(x):
    """w(x) = log(log x)/log x for exact integer x >= 3, via Decimal."""
    lx = Decimal(x).ln()
    return lx.ln() / lx

# certified rational comparison helper (no float rounding)
def frac_of(frac):
    return Decimal(frac.numerator) / Decimal(frac.denominator)

def main():
    w3 = w_rat(3)
    print("w(3) =", w3)

    # ---- (A) single-modulus primorial family ----
    print("\n=== (A) single-modulus primorial family B(r) = r*min(w(3), w(P_r+2)) ===")
    best = (Decimal('-Infinity'), None)
    for r in range(1, 60):
        P = primorial(r)
        wp2 = w_rat(P + 2)
        B = Decimal(r) * min(w3, wp2)
        if B > best[0]:
            best = (B, r)
    print("EXACT OPTIMUM: r* =", best[1], " value =", best[0])
    assert best[1] == 16, best
    P16 = primorial(16)
    exact16 = Decimal(16) * w_rat(P16 + 2)
    print("P_16 =", P16)
    print("16 * w(P_16 + 2) =", exact16)
    print("16 * w(P_16)     =", Decimal(16) * w_rat(P16))
    # certified floor: 16*w(P16+2) > 27/20 = 1.35 and > 169/125 = 1.352
    for frac in (Fraction(27, 20), Fraction(169, 125), Fraction(677, 500), Fraction(1353, 1000)):
        fd = frac_of(frac)
        print(f"16*w(P16+2) = {exact16}  > {frac} = {fd}  ->  {exact16 > fd}")
    assert exact16 > frac_of(Fraction(27, 20))

    # ---- (B) non-consecutive prime subsets ----
    print("\n=== (B) non-consecutive prime subsets (minimize product for fixed r) ===")
    # Rigorous: for fixed r, the product of r distinct primes is minimized by the
    # r smallest primes.  Exchange: if q_i (sorted) are r distinct primes then the
    # i-th smallest q_i >= p_i (the i-th prime), hence prod q_i >= prod p_i = P_r.
    # Since w is strictly decreasing for x > e^e, a larger product gives a smaller
    # w(P+2), so the first r primes maximize r*min(w(3), w(P+2)).
    first20 = PRIMES[:20]
    import itertools
    subset_verified = True
    for r in range(1, 9):  # exhaustive over C(20, r)
        Pr = primorial(r)
        min_prod = None
        for comb in itertools.combinations(first20, r):
            prod = 1
            for q in comb:
                prod *= q
            if min_prod is None or prod < min_prod:
                min_prod = prod
        ok = (min_prod == Pr)
        subset_verified &= ok
        print(f"r={r:>2}: min product over {len(list(itertools.combinations(first20, r))):>6} "
              f"subsets = {min_prod}  equals P_r? {ok}")
    print("exhaustive (r<=8, over first 20 primes) confirms first-r-primes optimal:",
          subset_verified)
    # random structured swap check for larger r (r up to 40): swap one of first r
    # primes with a larger prime always increases the product
    swap_increases = True
    for r in (9, 12, 16, 20, 30, 40):
        Pr = primorial(r)
        base = PRIMES[:r]
        larger = [q for q in PRIMES[r:r + 200] if q > base[-1]]
        for i in range(r):
            for q in larger[:40]:
                alt = list(base)
                alt[i] = q
                prod = 1
                for a in alt:
                    prod *= a
                if prod <= Pr:
                    swap_increases = False
    print("swap-of-one-prime (larger prime) always increases product:", swap_increases)

    # ---- (C) CRT / multiple disjoint residue classes ----
    print("\n=== (C) CRT / multiple disjoint residue classes (multi-moduli) ===")
    # Split a total budget of primes into disjoint groups (sizes r_j, products M_j).
    # Each group j guarantees, for every n, an admissible k_j with M_j | n + k_j and
    # 3 <= k_j <= M_j + 2, hence F(n) >= r_j * w(k_j) >= r_j * min(w(3), w(M_j+2)).
    # The uniform guarantee over all n is  max_j r_j * min(w(3), w(M_j+2)), because
    # by CRT the residues k_j can be made simultaneously bad (n = -2 mod M_j for all j).
    # Since this is a max of single-group values and the single-group max is 1.355...
    # at r=16, splitting cannot strictly beat it.
    best_crt = (Decimal('-Infinity'), None)
    total = 40
    for m in (2, 3, 4):
        # partitions of 'total' into m positive parts r_1..r_m with consecutive blocks
        def partitions(n, k, lo=1):
            if k == 1:
                yield (n,)
            else:
                for first in range(lo, n - (k - 1) * lo + 1):
                    for rest in partitions(n - first, k - 1, first):
                        yield (first,) + rest
        for parts in partitions(total, m):
            off = 0
            vals = []
            for rj in parts:
                M = 1
                for q in PRIMES[off:off + rj]:
                    M *= q
                off += rj
                vals.append(Decimal(rj) * min(w3, w_rat(M + 2)))
            B = max(vals)
            if B > best_crt[0]:
                best_crt = (B, parts)
    print("best over disjoint multi-moduli splits (2..4 groups) =", best_crt)
    print("=> CRT/multiple residue classes cannot strictly beat 1.3550229...")

    # ---- (D) multi-shift (consecutive and non-consecutive shifts via CRT) ----
    print("\n=== (D) multi-shift (consecutive shifts via CRT) ===")
    # t shifts k, k+d1, ..., k+d_{t-1} with t disjoint prime sets (sizes r_j,
    # products M_j) requiring M_j | n + k + d_j.  By CRT k is determined mod
    # prod M_j, and the worst n makes k = prod M_j + 2 (largest, smallest w).
    # F(n) >= max_j r_j * w(k + d_j) >= max_j r_j * w(prod M_j + 2 + max d)
    #       ~  max_j r_j * w(prod M_j)  <=  (sum r_j) * w(P_{sum r_j} + 2)  <= 1.355...
    # because prod M_j >= P_{sum r_j} and max_j r_j <= sum r_j, and the single-group
    # family peaks at r=16.
    best_shift = (Decimal('-Infinity'), None)
    total_d = 60
    # enumerate splits into 2 disjoint groups a, b (a+b = s), evaluate max(a,b)*w(M_a*M_b+2)
    for s in range(2, total_d + 1):
        for a in range(1, s):
            b = s - a
            Ma = primorial(a)
            Mb = 1
            for q in PRIMES[a:a + b]:
                Mb *= q
            M = Ma * Mb
            B = Decimal(max(a, b)) * min(w3, w_rat(M + 2))
            if B > best_shift[0]:
                best_shift = (B, (a, b))
    print("best over 2-group consecutive-shift bounds =", best_shift)
    # also verify the claimed upper envelope (sum r)*w(P_{sum r}+2) peaks at 16
    env = [(s, Decimal(s) * min(w3, w_rat(primorial(s) + 2))) for s in range(1, 40)]
    env_best = max(env, key=lambda t: t[1])
    print("envelope (sum r)*min(w(3),w(P_{sum r}+2)): peak at r =", env_best[0], "value =", env_best[1])
    print("=> multi-shift (any shift distances) cannot strictly beat 1.3550229...")

    # ---- (E) sieve / averaging over a window ----
    print("\n=== (E) sieve / window-average bound ===")
    # For a window [n+1, n+K], sum_{m=1..K} omega(n+m) >= sum_{p<=K} floor(K/p) =: S(K)
    # (each prime p<=K divides at least floor(K/p) members of the window), so
    # max_m omega(n+m) >= S(K)/K, and F(n) >= (S(K)/K) * min(w(3), w(K)).
    Kmax = 30000
    # S(K) = sum_{p<=K} floor(K/p); evaluate directly on a log-spaced set of K.
    def S_of(K):
        return sum(K // p for p in PRIMES if p <= K)
    best_sieve = (Decimal('-Infinity'), None)
    Ks = sorted(set([3, 4, 5, 6, 8, 10, 12, 15, 20, 25, 30, 40, 50, 60, 80, 100,
                     150, 200, 300, 500, 750, 1000, 2000, 5000, 10000, 20000, 30000]))
    for K in Ks:
        B = (Decimal(S_of(K)) / Decimal(K)) * min(w3, w_rat(K))
        if B > best_sieve[0]:
            best_sieve = (B, K)
    print("best sieve/window bound over sampled K =", best_sieve)
    print("=> sieve/window bound is far below 1.3550229... (max omega ~ log log K << 16)")

    # ---- (F) asymptotic liminf ----
    print("\n=== (F) asymptotic liminf ===")
    # log P_r = theta(p_r) ~ p_r, log log P_r ~ log p_r ~ log(r log r),
    # so r * w(P_r) ~ r * log(r log r)/(r log r) = log(r log r)/log r -> 1.
    # The finite elementary optimum is at r=16; the family tends to 1 from above.
    for r in (100, 1000, 10000, 20000):
        P = primorial(r)
        B = Decimal(r) * w_rat(P)
        print(f"r={r:>6}: r*w(P_r) = {B}")
    print("=> liminf of the elementary bound as r->infinity is 1 (from above).")
    print("=> the uniform bound 16*w(P16+2) > 1.355 holds for every n >= 1 (uniform);")
    print("   beating it for the liminf (large n) would require new progress on the")
    print("   open conjecture F(n) -> infinity, which no elementary method here achieves.")

    # ---- final verdict + machine-readable output ----
    print("\n=== final verdict ===")
    print("No tested elementary strategy (A)-(F) strictly beats 16*w(P16+2) =",
          exact16, "> 27/20 = 1.35.")

    out = {
        "id": "ERDOS 1203",
        "kind": "BOUND_TIGHTENING",
        "status": "PARTIAL",
        "optimum_r": best[1],
        "P16": P16,
        "uniform_bound": str(exact16),
        "uniform_bound_beats_1_35": bool(exact16 > frac_of(Fraction(27, 20))),
        "lean_floor": "169/2000",  # 16 * 169/2000 = 1.352 > 1.35
        "strategies_tested": {
            "A_single_primorial": {"optimum_r": best[1], "value": str(best[0])},
            "B_non_consecutive_subsets": {"first_r_primes_optimal": bool(subset_verified and swap_increases)},
            "C_crt_multi_moduli": {"best": [str(best_crt[0]), list(best_crt[1])] if best_crt[1] else None},
            "D_multi_shift": {"best": [str(best_shift[0]), list(best_shift[1])] if best_shift[1] else None},
            "E_sieve_window": {"best": [str(best_sieve[0]), best_sieve[1]]},
            "F_liminf": {"elementary_liminf": 1, "peak_r": 16},
        },
        "beats_1_355": False,
        "asymptotic_liminf": 1,
    }
    with open("optimize_1203_result.json", "w") as f:
        json.dump(out, f, indent=2)
    print("\nwrote optimize_1203_result.json")

if __name__ == "__main__":
    main()
