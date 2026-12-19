"""Exact checks for Fourth traces of prime Hankel matrices in short bands.

The Euler product certificate uses only integer and rational comparisons.
A tail bound from Section 7 is applied after the last prime tested.
"""

from fractions import Fraction as F
from itertools import combinations, product
from math import prod


def primes(bound):
    flags = [True] * (bound + 1)
    for p in range(2, bound + 1):
        if flags[p]:
            yield p
            for m in range(p * p, bound + 1, p):
                flags[m] = False


def counts(p, d):
    # Ordered lists of d-1 residues. Zero is the first, fixed root.
    if d == 3:
        return (1, 3 * (p - 1), (p - 1) * (p - 2))
    if d == 4:
        return (1, 7 * (p - 1), 6 * (p - 1) * (p - 2),
                (p - 1) * (p - 2) * (p - 3))
    raise ValueError(d)


def local(p, d):
    sizes = counts(p, d)
    assert sum(sizes) == p**(d - 1)
    numerators = [max(p - r, 0) * p**(d - 1) for r in range(1, d + 1)]
    denominator = (p - 1)**d
    assert sum(s * x for s, x in zip(sizes, numerators)) == denominator * p**(d - 1)
    num = sum(s * x**(d - 1) for s, x in zip(sizes, numerators))
    return F(num, p**(d - 1) * denominator**(d - 1))


def constant_check():
    cutoff = 10_000
    tested = list(primes(cutoff))[1:]
    for p, d in product(tested[:6], (3, 4)):
        direct = [0] * d
        for roots in product(range(p), repeat=d - 1):
            direct[len({0, *roots}) - 1] += 1
        assert tuple(direct) == counts(p, d)
    four = [local(p, 4) for p in tested]
    assert all(v >= 1 for v in four)
    assert all(v <= 1 + F(400, p**3) for v, p in zip(four, tested) if p >= 101)
    # exp(t) <= (1-t)^(-1) for 0 <= t < 1.
    prefix = prod(four)
    upper = prefix / (1 - F(200, cutoff**2))
    assert F(59119, 10000) < prefix <= upper < F(59120, 10000)
    # log 2 = 2 atanh(1/3).
    log_lower = 2 * sum(F(1, (2 * j + 1) * 3**(2 * j + 1)) for j in range(7))
    assert log_lower > F(693147, 10**6)
    assert 3072**3 * F(2, 3) * upper < 21022**3 * log_lower**12
    assert 146**2 > 2 * 146 + 21022
    return len(tested)

def cutoff_checks():
    tested = 0
    pp = (3, 5, 7, 11)
    for d in (3, 4):
        b = {p: F(p, p - 1)**d - 1 for p in pp}
        for sizes in product(*(range(1, min(p, d + 1)) for p in pp)):
            a = {p: F(r, p - r) for p, r in zip(pp, sizes)}
            ratios = prod(max(1, (1 + b[p]) / (1 + a[p])) for p in pp)
            for bound in (1, 4, 12, 40, 110, 385, 1155):
                subsets = [s for k in range(len(pp) + 1) for s in combinations(pp, k)
                           if prod(s) <= bound]
                ha = sum(prod(a[p] for p in s) for s in subsets)
                hb = sum(prod(b[p] for p in s) for s in subsets)
                assert hb <= ratios * ha
                tested += 1

    def harmonic(d, bound):
        if d == 0:
            return F(1)
        return sum(harmonic(d - 1, bound // n) / n for n in range(1, bound + 1))

    def baseline(d, bound, start=2):
        ans = F(1)
        for p in primes(bound):
            if p >= start:
                ans += (F(p, p - 1)**d - 1) * baseline(d, bound // p, p + 1)
        return ans

    for d, bound in product((2, 3, 4), (1, 2, 5, 12, 24, 45)):
        assert baseline(d, bound) >= harmonic(d, bound)
    return tested


def trace_check(n, h, P, w):
    # Indices of the nonzero strip and their positions in the weight array.
    target = {n + 2 * i: i for i in range(h)}
    a = {p: {q: target[p + q] for q in P if p + q in target} for p in P}
    W = sum(v**2 for v in w)
    M = sum(w[i]**2 for row in a.values() for i in row.values())
    D = sum(w[i]**4 for row in a.values() for i in row.values())
    G = B = R = 0
    labels = {}
    for p, r in product(P, repeat=2):
        common = a[p].keys() & a[r].keys()
        G += sum(w[a[p][q]] * w[a[r][q]] for q in common)**2
        for q, t in product(common, repeat=2):
            if q == t:
                continue
            i, j, s, u = a[p][q], a[r][q], a[p][t], a[r][t]
            assert i + u == j + s
            term = w[i] * w[j] * w[s] * w[u]
            if p == r:
                B += term
            else:
                R += term
                key = i, j, s, u
                labels[key] = labels.get(key, 0) + 1
                assert r == p + 2 * (j - i)
                assert q == n + 2 * i - p and t == n + 2 * s - p

    for (i, j, s, u), value in labels.items():
        direct = sum(p + 2 * (j - i) in P and n + 2 * i - p in P and n + 2 * s - p in P
                     for p in P)
        assert value == direct
    assert D <= G == D + 2 * B + R <= 2 * W * M + R
    if sum(v != 0 for v in w) == 1:
        assert G == D
    absolute = sum(mult * abs(prod(w[i] for i in key)) for key, mult in labels.items())
    assert abs(R) <= absolute
    assert absolute**3 <= W**6 * sum(mult**3 for mult in labels.values())
    return len(labels)


def trace_checks():
    cases = labels = 0
    for n, h in [(28, 3), (42, 4), (66, 6), (112, 7), (180, 8), (300, 10)]:
        full = set(primes(n + 2 * h))
        for P in (full, {p for p in full if p < n}, {p for p in full if p % 5 < 4}):
            vectors = [[1] * h, [(i * 3 + n) % 7 - 3 for i in range(h)]]
            vectors += [[int(i == j) for i in range(h)] for j in range(h)]
            for w in vectors:
                cases += 1
                labels += trace_check(n, h, P, w)
    return cases, labels


def grid_checks():
    # First check the local energy formula, including the prime 3.
    psi_upper = F(1)
    for p in list(primes(30))[1:]:
        excess = F(6 * p - 16, (p - 2)**4)
        assert F(1, (p - 1)**3) <= excess
        psi_upper *= 1 + excess
        for n in (0, 1, 2):
            forbidden = {0, n % p}
            allowed = set(range(p)) - forbidden
            count = sum((x + d) % p in allowed and (x + e) % p in allowed and
                        (x + d + e) % p in allowed
                        for x, d, e in product(allowed, range(p), range(p)))
            ratio = F(count * p, len(allowed)**4)
            assert ratio == 1 + (F(1, (p - 1)**3) if n == 0 else excess)
    assert psi_upper < F(373, 100)
    assert 6 * F(31, 29)**4 < 8
    assert psi_upper / (1 - F(4, 30**2)) < 4

    examples = nondegenerate = 0
    for n, width, stride, offset in product((28, 60, 90, 120, 180, 210, 300, 420),
                                             (4, 8, 16), (1, 2), (-7, 0, 1)):
        pp = set(primes(n))
        height = (n + 8) // (stride * width) + 2
        value = lambda i, j: offset + stride * (i * width + j)
        mark = lambda p: p >= 3 and p in pp and n - p in pp
        rows = [{j for j in range(width) if mark(value(i, j))} for i in range(height)]
        col_sizes = [sum(j in row for row in rows) for j in range(width)]
        trace = sum(len(row & other)**2 for row, other in product(rows, repeat=2))
        repeated = sum(len(row)**2 for row in rows) + sum(c * (c - 1) for c in col_sizes)
        triples = set()
        for i, k in product(range(height), repeat=2):
            if i == k:
                continue
            for j, h in product(rows[i] & rows[k], repeat=2):
                if j == h:
                    continue
                a, b, p = k - i, h - j, value(i, j)
                d, e = stride * width * a, stride * b
                assert 0 < abs(d) < n and 0 < abs(b) < width and e % 2 == 0
                assert abs(d) + abs(e) < n
                shifts = (0, d, e, d + e)
                assert all(mark(p + x) for x in shifts)
                roots = {y for x in shifts for y in (-x, n - x)}
                assert len(roots) == 8
                assert (p, a, b) not in triples
                triples.add((p, a, b))
        steps = [(a, b) for a in range(-height, height) for b in range(-width + 1, width)
                 if a and b and abs(a * stride * width) < n and stride * b % 2 == 0]
        assert len(steps) <= 2 * n
        assert trace == repeated + len(triples)
        examples += 1
        nondegenerate += len(triples)
    assert nondegenerate > 0
    return examples, nondegenerate


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without optimization to keep assertions enabled.")
    print("Odd primes in the constant certificate", constant_check())
    print("Cutoff comparisons", cutoff_checks())
    cases, labels = trace_checks()
    print("Matrices", cases)
    print("Nonempty label quadruples counted across the matrices", labels)
    grids, triples = grid_checks()
    print("Prime-pair grids", grids)
    print("Nondegenerate ordered rectangles", triples)
