"""Exact checks for the higher even moments. Only the standard library is needed."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import prod


def sums(points, signs, p):
    hist = Counter({0: 1})
    for e in signs:
        new = Counter()
        for x in points:
            for y, n in hist.items():
                new[(e * x + y) % p] += n
        hist = new
    return hist


def local_moments():
    """Check (16), including every possible number of negative signs."""
    cases = 0
    for p in (2, 3, 5, 7):
        full = set(range(p))
        for b in range(1, p + 1):
            for block in combinations(range(p), b):
                for h in range(2, 6):
                    def moment(counts, size):
                        return p * sum(n*n for n in counts.values()) - size**(2*h)

                    d = moment(sums(full - set(block), [1]*h, p), p - b)
                    assert 0 <= d <= p * (p-b)**(2*h-1)
                    for j in range(h+1):
                        counts = sums(block, [-1]*j + [1]*(h-j), p)
                        assert moment(counts, b) == d
                        residuals = [p*counts[m] - b**h for m in range(p)]
                        assert sum(x*x for x in residuals) == p*d
                        assert max(map(abs, residuals)) <= b * (p-b)**(h-1)
                        cases += 1
    return cases


def incidences(block, p, h, tolerance):
    """Count kept solutions and test the deletion bound at each vertex."""
    signs = [1]*h + [-1]*h
    subsets = list(combinations(range(2*h), h))
    s = len(subsets)
    assert all(sum(i in J for J in subsets) == s//2 for i in range(2*h))
    bad = {}
    opposite = {}
    counts = {}
    for J in subsets:
        opposite[J] = tuple(i for i in range(2*h) if i not in J)
        counts[J] = sums(block, [signs[j] for j in J], p)
        bad[J] = {m for m in range(p) if
                  abs(p * counts[J][m] - len(block)**h) > tolerance * len(block)**h}

    def label(J, x):
        return sum(signs[j] * y for j, y in zip(J, x)) % p

    def vertex(J, x):
        return J, tuple(x[j] for j in J)

    full_count = Counter()
    kept_count = Counter()
    affected = Counter()
    classes = Counter()
    for xs in product(block, repeat=2*h-1):
        last = sum(e*x for x, e in zip(xs, signs)) % p
        if last not in block:
            continue
        solution = xs + (last,)
        vertices = [vertex(J, solution) for J in subsets]
        flags = {J: label(J, x) in bad[J] for J, x in vertices}
        for J, x in vertices:
            assert label(J, x) == -label(*vertex(opposite[J], solution)) % p
            assert flags[J] == flags[opposite[J]]
        r = sum(flags.values())
        classes['mixed' if 0 < r < s else 'all bad' if r else 'kept'] += 1
        full_count.update(vertices)
        if not r:
            kept_count.update(vertices)
        elif r != s:
            # Use weights a on bad slots, a**(1-s) on good ones, with 0<a<1.
            assert r + (1-s)*(s-r) <= 0
        for J, x in vertices:
            if r - 2*flags[J] > 0:
                affected[J, x] += 1

    for J in subsets:
        bound = p**(h-2) * sum(len(bad[K]) for K in subsets if K not in (J, opposite[J]))
        for x in product(block, repeat=h):
            m = label(J, x)
            assert full_count[J, x] == counts[J][m] == counts[opposite[J]][-m % p]
            assert affected[J, x] <= bound
            if m not in bad[J]:
                assert full_count[J, x] - kept_count[J, x] == affected[J, x]
    return classes


def crt_completion(primes, h):
    """Check the residue averages used in (22) and its weighted application."""
    k = h-1
    period = prod(primes)
    allowed = {}
    avg = {}
    density = {}
    for p in primes:
        # Set the first h coordinates to 1. Count legal completions
        # among the nonzero classes, with an integer weight on each.
        permitted = {}
        for x in product(range(1, p), repeat=k):
            last = (h - sum(x)) % p
            if last:
                permitted[x] = last + sum(y*y for y in x)
        low = min(permitted.values())
        allowed[p] = {x: Fraction(value, low)-1 for x, value in permitted.items()}
        density[p] = Fraction(len(permitted), p**k)
        avg[p] = sum(allowed[p].values()) / p**k
        assert low * (density[p] + avg[p]) == Fraction(sum(permitted.values()), p**k)
    divisors = [d for r in range(len(primes)+1) for d in combinations(primes, r)]
    totals = Counter()
    full = 0
    for x in product(range(period), repeat=k):
        values = {p: allowed[p].get(tuple(y % p for y in x)) for p in primes}
        if any(v is None for v in values.values()):
            continue
        full += prod(1+v for v in values.values())
        for d in divisors:
            totals[d] += prod(values[p] for p in d)
    for d in divisors:
        assert totals[d] == period**k * prod(avg[p] if p in d else density[p] for p in primes)
    assert full == sum(totals.values()) == period**k * prod(avg[p]+density[p] for p in primes)
    return len(divisors)


if __name__ == "__main__":
    print("Signed local distributions:", local_moments())
    checks = [
        ((0, 1), 2, 4), ((1, 2), 3, 3), ((1, 2, 3, 4), 5, 2),
        ((1, 2, 3, 4), 5, 3), ((2, 3, 4, 5, 6), 7, 2),
    ]
    classes = Counter()
    for block, prime, order in checks:
        for eta in (Fraction(1, 4), Fraction(1, 8)):
            classes.update(incidences(block, prime, order, eta))
    assert min(classes[k] for k in ('kept', 'mixed', 'all bad')) > 0
    print("Solution incidences by status:", dict(classes))
    print("Divisor averages:", sum(crt_completion(p, h) for p, h in [
        ((2, 3, 5), 2), ((3, 5, 7), 3), ((2, 3), 4),
    ]))
