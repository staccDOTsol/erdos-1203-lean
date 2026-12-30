#!/usr/bin/env python3
"""Finite comparisons for Erdős #1203. No inference about unsampled cases."""
import argparse
from fractions import Fraction
from functools import cache
from hashlib import sha256
from itertools import combinations
import json
from math import comb, isqrt, prod
from pathlib import Path
import sys
from typing import NamedTuple


def require(ok, message):
    if not ok:
        raise ValueError(message)


def primes_upto(n):
    sieve = bytearray([1]) * (n + 1)
    sieve[:2] = b'\0\0'
    for p in range(2, isqrt(n) + 1):
        if sieve[p]:
            for m in range(p * p, n + 1, p):
                sieve[m] = 0
    return [p for p, prime in enumerate(sieve) if prime]


PRIMES = primes_upto(230000)


@cache
def primorial(r):
    require(1 <= r <= len(PRIMES), f'missing primes for r={r}')
    return prod(PRIMES[:r])


# Integer intervals in units of 1/S. At s=60 even the shift by one can
# change the score in the 120th decimal place.
PLACES = 140
S = 10 ** PLACES
TERMS = 150


def ceil_div(a, b):
    return -(-a // b)


# For t <= 1/3 the tail of 2*atanh(t) from odd power j onward is at most
# 2*(1/3)^j / (j*(1-1/9)). Round the bound outward in scaled units.
J = 2 * TERMS + 1
TAIL = ceil_div(9 * S, 4 * J * 3**J)


def log_reduced(p, q):
    """Enclose S*ln(p/q) for 1 <= p/q <= 2, via nonnegative terms."""
    require(0 < q <= p <= 2*q, 'log reduction outside [1,2]')
    # t=(p-q)/(p+q). Bound t and t^2 before forming successive odd powers.
    n, d = (p-q)*S, p+q
    lo, hi = n // d, ceil_div(n, d)
    square_lo, square_hi = lo*lo // S, ceil_div(hi*hi, S)
    lower, upper = 0, TAIL
    for j in range(1, J, 2):
        lower += (2*lo) // j
        upper += ceil_div(2*hi, j)
        lo, hi = (lo*square_lo) // S, ceil_div(hi*square_hi, S)
    return lower, upper


LN2 = log_reduced(2, 1)


def log_ratio(p, q):
    """Enclose S*ln(p/q) by factoring out an exact power of two."""
    require(p >= q > 0, 'expected ratio >= 1')
    e = p.bit_length() - q.bit_length()
    if (q << e) > p:
        e -= 1
    lo, hi = log_reduced(p, q << e)
    return e*LN2[0] + lo, e*LN2[1] + hi


@cache
def weight(x):
    require(x >= 3, 'inadmissible shift')
    lo, hi = log_ratio(x, 1)
    require(hi >= lo > S, 'unresolved positive log')
    # ln is increasing. Divide the lower numerator by the upper denominator
    # and conversely. All quantities are positive.
    a, b = log_ratio(lo, S)[0], log_ratio(hi, S)[1]
    require(b >= a > 0, 'unresolved positive log-log')
    return (S*a) // hi, ceil_div(S*b, lo)


class Score(NamedTuple):
    """The exact expression factor * w(x), including its symbolic tie key."""
    factor: int | Fraction
    x: int

    @cache
    def bounds(self):
        a, b = weight(self.x)
        p, q = self.factor.numerator, self.factor.denominator
        require(p > 0, 'nonpositive score multiplier')
        return (p*a) // q, ceil_div(p*b, q)

    def compare(self, other):
        if self == other:
            return 0
        lo, hi = self.bounds()
        a, b = other.bounds()
        if lo > b:
            return 1
        if hi < a:
            return -1
        raise ValueError('unresolved score comparison (overlapping enclosures)')

    def above(self, p, q):
        lo, hi = self.bounds()
        require(q > 0, 'invalid threshold denominator')
        if lo*q > p*S:
            return True
        if hi*q <= p*S:
            return False
        raise ValueError(f'unresolved comparison to {p}/{q}')


def endpoint(factor, left, length):
    """Minimum over exactly length admissible shifts, using unimodality."""
    require(left >= 3 and length > 0, 'invalid shift interval')
    right = left + length - 1
    a, b = Score(factor, left), Score(factor, right)
    return a if a.compare(b) <= 0 else b


def maximum(scores):
    it = iter(scores)
    best = next(it)
    for score in it:
        if score.compare(best) > 0:
            best = score
    return best


# These parameters drive both the independent numerical comparisons and
# the Lean declarations replayed by the embedded smoke contract.
# (r, minimum k, floor numerator, floor denominator)
UNIFORM = ((16, 3, 135502, 100000), (9, 4, 138401, 100000))
# (omega lower bound, left endpoint, enlarged right endpoint, floor)
CONDITIONAL = ((5, 6, 432, 1485, 1000), (7, 4, 62208, 1522, 1000))


def model_checks():
    rows = []
    for r, start, p, q in UNIFORM:
        end = primorial(r) + start - 1
        require(single(r, start).x == end, f'unexpected P{r} bottleneck')
        rows.append((r, end, p, q))
    for r, start, end, p, q in CONDITIONAL:
        rows.extend((r, x, p, q) for x in (start, end))
    results = []
    for r, x, p, q in rows:
        score = Score(r, x)
        require(score.above(p, q), f'failed strict floor {r}*w({x}) > {p}/{q}')
        results.append(dict(multiplier=r, x=x, strict_floor=[p, q], interval=score.bounds(),
                            margin_lower=score.bounds()[0] - ceil_div(S*p, q)))
    return results


def lean_spec():
    names = {16: 'sixteen', 9: 'nine', 5: 'five', 7: 'seven'}
    lines = ['-- BEGIN numerical checks']

    def check(r, x, p, q, suffix):
        lines.extend([f'example : M.lt (ofFracM M {p} {q}) (M.mul (ofNatM M {r}) (wM M (ofNatM M {x}))) :=',
                      f'  {names[r]}_w_{suffix}_gt_{p} M'])

    var = 'variable {α : Type} (M : LogExpModel α)'
    lines.extend(['section UniformEndpoints', 'open Erdos1203Analytic', var])
    for r, start, p, q in UNIFORM:
        lines.extend([f'example : P{r} = {primorial(r)} := rfl',
                      f'example : N{r} = P{r} + {start-1} := rfl'])
        check(r, f'N{r}', p, q, f'P{r}_add_{start-1}')
    lines.extend(['end UniformEndpoints', 'section ConditionalEndpoints', 'open Erdos1203Liminf', var])
    for r, start, end, p, q in CONDITIONAL:
        for x in (start, end):
            check(r, x, p, q, x)
    lines.extend(['end ConditionalEndpoints', '-- END numerical checks'])
    return '\n'.join(lines)


def comparisons(score):
    base, improved = (Score(r, primorial(r) + start - 1) for r, start, _, _ in UNIFORM)
    return dict(interval=score.bounds(), above_1355_over_1000=score.above(1355, 1000),
                vs_P16_plus_2=score.compare(base), vs_P9_plus_3=score.compare(improved))


def summarize(rows, expected):
    """Compare only the indicated finite scores. A tie must be symbolic."""
    require(len(rows) == expected > 0, f'incomplete sweep {len(rows)}/{expected}')
    best = maximum(rows.values())
    winners = [key for key, score in rows.items() if score == best]
    runner_upper = max(s.bounds()[1] for s in rows.values() if s != best)
    gap = best.bounds()[0] - runner_upper
    require(gap > 0, 'unresolved finite maximum')
    # Include every evaluated key and its exact score expression in the
    # replay digest, even if a change leaves the winner unchanged.
    digest = sha256()
    for key, score in rows.items():
        digest.update(f'{key} {score.factor} {score.x}\n'.encode('ascii'))
    return dict(comparisons(best), count=len(rows), first_best=winners[0], ties=len(winners),
                gap_lower=gap, scores_sha256=digest.hexdigest())


def single(r, start):
    return endpoint(r, start, primorial(r))


def products():
    """B. Compare integer products only. Small r need no decreasing-w claim."""
    counts, swaps = {}, {}
    for r in range(1, 9):
        smallest, count = None, 0
        for group in combinations(PRIMES[:20], r):
            value = prod(group)
            count += 1
            if smallest is None or value < smallest:
                smallest = value
        require(count == comb(20, r) and smallest == primorial(r), f'bad subset sweep r={r}')
        counts[r] = count
    for r in (9, 12, 16, 20, 30, 40):
        count = 0
        for p in PRIMES[:r]:
            for q in PRIMES[r:r+40]:
                require(primorial(r) // p * q > primorial(r), f'failed swap r={r}')
                count += 1
        require(count == 40*r, f'incomplete swaps r={r}')
        swaps[r] = count
    require(sum(counts.values()) == 263949 and sum(swaps.values()) == 5080, 'missing products')
    # At r=1,2 the primorial endpoint P_r+2 is below 16. The bound
    # already hits its cap r*w(3), regardless of any exchange argument.
    require(all(single(r, 3).x == 3 for r in (1, 2)), 'failed small-product check')
    return dict(subsets_first_20=counts, swaps_next_40=swaps)


def partitions():
    """C. Ordered, nonempty consecutive blocks, with one shift per block."""
    rows = {}
    for m in (2, 3, 4):
        splits = {}
        for cuts in combinations(range(1, 40), m-1):
            sizes, scores, moduli = [], [], []
            left = 0
            for right in (*cuts, 40):
                r, modulus = right-left, prod(PRIMES[left:right])
                require(r > 0, 'empty block')
                sizes.append(r)
                moduli.append(modulus)
                scores.append(endpoint(r, 3, modulus))
                left = right
            require(sum(sizes) == 40 and prod(moduli) == primorial(40), 'bad block coverage')
            # Check simultaneous feasibility of the endpoint choices. For
            # each block n = -3 or -2 mod M according to its own minimum.
            n = 0
            for modulus, score in zip(moduli, scores):
                rest = primorial(40) // modulus
                n -= score.x * rest * pow(rest, -1, modulus)
            n %= primorial(40)
            require(all((n+s.x) % mod == 0 for s, mod in zip(scores, moduli)), 'CRT failed')
            splits[tuple(sizes)] = maximum(scores)
        rows[m] = summarize(splits, comb(39, m-1))
        require(rows[m]['vs_P16_plus_2'] == 0 and rows[m]['ties'] == comb(23, m-2),
                f'unexpected partition result for m={m}')
    require(sum(row['count'] for row in rows.values()) == 9919, 'incomplete partitions')
    return rows


def shifts():
    """D. For n+k = z mod P_s, choose k in [3,P_s+2] by CRT."""
    reference = {s: single(s, 3) for s in range(1, 40)}
    results = {}
    for d in (1, 2):
        rows, higher = {}, set()
        for s in range(2, 61):
            modulus = primorial(s)
            for a in range(1, s):
                b = s-a
                left, right = primorial(a), prod(PRIMES[a:s])
                require(left*right == modulus, 'bad shift split')
                z = left * ((-d * pow(left, -1, right)) % right)
                require(0 <= z < modulus and z % left == (z+d) % right == 0, 'bad CRT residue')
                # A lower bound on the maximum, without assuming both
                # individual minima can be attained at the same k.
                score = maximum([endpoint(a, 3, modulus), endpoint(b, 3+d, modulus)])
                rows[a, b] = score
                if s in reference and score.compare(reference[s]) > 0:
                    higher.add(s)
        results[d] = dict(summarize(rows, 1770), above_reference_at=sorted(higher))
        require(results[d]['first_best'] == (20, 1) and results[d]['ties'] == 1
                and higher == set(range(2, 15)), f'unexpected shift result at d={d}')
    require(set(results) == {1, 2}, 'missing shift distance')
    return dict(unshifted_1_to_39=summarize(reference, 39), distances=results)


WINDOWS = (3, 4, 5, 6, 8, 10, 12, 15, 20, 25, 30, 40, 50, 60, 80, 100,
           150, 200, 300, 500, 750, 1000, 2000, 5000, 10000, 20000, 30000)


def windows():
    """E. Each p <= K hits at least floor(K/p) of n+3 through n+K+2."""
    counts, scores = {}, {}
    for k in WINDOWS:
        counts[k] = sum(k // p for p in PRIMES if p <= k)
        scores[k] = endpoint(Fraction(counts[k], k), 3, k)
    require(counts[30000] == 76455, 'wrong prime incidence sum')
    row = summarize(scores, 27)
    require(row['first_best'] == 30000 and row['ties'] == 1, 'unexpected window result')
    return dict(row, prime_incidences=counts, start=3, end_offset=2)


def explore(checks):
    base, improved = UNIFORM
    a = {}
    for r, start, _, _ in UNIFORM:
        row = summarize({i: single(i, start) for i in range(1, 60)}, 59)
        require(row['first_best'] == r and row['ties'] == 1, f'unexpected scan at k_min={start}')
        a[start] = row
    require(a[base[1]]['vs_P16_plus_2'] == 0 and a[improved[1]]['vs_P16_plus_2'] > 0,
            'failed comparison of the uniform scores')
    floors = {f'{p}/{q}': single(16, 3).above(p, q)
              for p, q in ((27, 20), (169, 125), (677, 500), (1353, 1000), (1355, 1000))}
    require(all(floors.values()), 'failed P16 threshold comparison')
    b = products()
    c = partitions()
    d = shifts()
    e = windows()
    # F. Use the same shifted family, including the left endpoint.
    f = {}
    for r in (100, 1000, 10000, 20000):
        score = single(r, 3)
        require(score.x - primorial(r) == 2, f'wrong large-r endpoint at r={r}')
        f[r] = comparisons(score)
    require(len(f) == 4, 'incomplete large-r samples')
    return dict(status='finite_checks_passed', primes_up_to_230000=len(PRIMES),
                scale=S, atanh_terms=TERMS, reduced_log_tail_upper=TAIL,
                model_endpoint_checks=checks, P16_strict_comparisons=floors,
                comparators=dict(vs_P16_plus_2='16*w(P16+2)', vs_P9_plus_3='9*w(P9+3)',
                                 sign='-1 below, 0 equal, 1 above'),
                exploration=dict(A_r_1_to_59_by_min_shift=a, B_products=b,
                                 C_first_40_ordered_blocks=c, D_two_groups_2_to_60=d,
                                 E_sampled_windows=e, F_sampled_P_r_plus_2=f),
                unresolved=['global optimality', 'unsampled splits, shifts and windows',
                            'asymptotic limit', 'divergence of F(n)', 'real model instances',
                            'smooth-pair exclusions for specific cutoffs'])


def display(units, places=18):
    """Truncate a lower bound for display only."""
    return f'{units//S}.{units%S * 10**places // S:0{places}d}'


def report(result, digest):
    print(f"Prime sieve <=230000 count={len(PRIMES)} p20000={PRIMES[19999]}")
    print(f"Scale=10^{PLACES} atanh terms={TERMS} reduced log tail <= {TAIL} scaled unit(s)")
    for row in result['model_endpoint_checks']:
        p, q = row['strict_floor']
        print(f"{row['multiplier']}*w({row['x']}) > {p}/{q} margin >= {display(row['margin_lower'])}")

    def show(label, row):
        print(f"{label} count={row['count']} first_best={row['first_best']} ties={row['ties']} "
              f"score>={display(row['interval'][0])} >1.355={row['above_1355_over_1000']} "
              f"vs_P16={row['vs_P16_plus_2']:+d} vs_P9={row['vs_P9_plus_3']:+d}")

    a, b, c, d, e, f = result['exploration'].values()
    print("Finite score comparisons against 16*w(P16+2) and 9*w(P9+3)")
    for start, row in a.items():
        show(f'A r=1..59 k_min={start}', row)
    print(f"B products only first 20 r=1..8 subsets={sum(b['subsets_first_20'].values())} "
          f"next 40 r={list(b['swaps_next_40'])} swaps={sum(b['swaps_next_40'].values())}")
    for m, row in c.items():
        show(f'C consecutive blocks of 40 m={m}', row)
    show('D unshifted reference r=1..39', d['unshifted_1_to_39'])
    for distance, row in d['distances'].items():
        show(f'D total=2..60 d={distance}', row)
        print(f"  exceeds same-total reference at {row['above_reference_at']}")
    show('E sampled [3,K+2]', e)
    for r, row in f.items():
        print(f"F sampled r={r} P_r+2 family score>={display(row['interval'][0])}")
    print('Unresolved: ' + ', '.join(result['unresolved']))
    print(f"{result['status']} JSON SHA256={digest}")


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    options = parser.add_mutually_exclusive_group()
    options.add_argument('--lean-spec', action='store_true', help='emit just the checked Lean endpoints')
    options.add_argument('--output-dir', type=Path, help='save JSON in an existing external directory')
    args = parser.parse_args()
    require(sys.flags.optimize == 0, 'run without Python optimization')
    require(len(PRIMES) == 20437 and PRIMES[19999] == 224737 and PRIMES[-1] == 229981,
            'wrong prime inventory')
    checks = model_checks()
    if args.lean_spec:
        sys.stdout.buffer.write(lean_spec().encode('utf-8'))
        return
    result = explore(checks)
    data = (json.dumps(result, indent=2, sort_keys=True) + '\n').encode('utf-8')
    if args.output_dir is not None:
        directory = args.output_dir.resolve(strict=True)
        require(not directory.is_relative_to(Path(__file__).resolve().parent),
                'choose an output directory outside the checkout')
        path = directory / 'optimize_1203_result.json'
        with path.open('xb') as stream:
            stream.write(data)
        require(path.read_bytes() == data, 'saved JSON mismatch')
    report(result, sha256(data).hexdigest())


if __name__ == '__main__':
    try:
        main()
    except (ValueError, OSError) as error:
        sys.exit(f'FAILED: {error}')
