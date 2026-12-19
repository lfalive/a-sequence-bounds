"""Arithmetic checks for A cubic criterion for fourth moments on sifted sets.

Only Python's standard library is used. All comparisons are exact.
"""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import prod


def counts(points, p, sign):
    return Counter((x + sign * y) % p for x, y in product(points, repeat=2))


def norm(omega, p, sign):
    active = p - len(omega)
    u = counts(set(range(p)) - set(omega), p, sign)
    return [Q(p * u[x], active**2) for x in range(p)]


def local_checks():
    placements = 0
    signs = (1, -1)
    for p in (5, 7, 11, 13):
        for nu in range(p // 4 + 1):
            for omega in combinations(range(p), nu):
                placements += 1
                theta = Q(nu, p)
                good = set(range(p)) - set(omega)
                u = {s: counts(good, p, s) for s in signs}
                for s in signs:
                    rho = counts(omega, p, s)
                    assert sum(rho.values()) == nu**2
                    assert sum(norm(omega, p, s)) == p
                    for m in range(p):
                        # Direct counts and the normalized local upper bound.
                        assert u[s][m] == p - 2 * nu + rho[m]
                        alpha = Q(u[s][m], p)
                        base = (1 - 2 * theta) / (1 - theta)**2
                        factor = base * (1 + theta**2 / ((1 - 2 * theta) * alpha))
                        assert factor == 1 + theta**2 * (1 - alpha) / ((1 - theta)**2 * alpha)
                        assert factor <= 1 + 8 * theta**3
                        xs = [x for x in good if (s * (m - x)) % p in good]
                        assert len(xs) == u[s][m]
                        for tau, eps, b in product(signs, signs, range(p)):
                            value = sum(u[tau][(eps * x + b) % p] for x in xs)
                            assert value <= (p - 2 * nu) * len(xs) + nu**2
                if omega == tuple(range(nu)):
                    e = sum(x**2 for x in u[1].values())
                    assert Q(e, p**3) == ((1 - theta)**4
                                           + Q(2 * nu**3 + nu, 3 * p**3) - theta**4)
                    assert Q(e * p, (p - nu)**4) >= 1 + Q(5, 12) * theta**3
    return placements


def period_checks():
    cases = ((5,), (7,), (11,), (13,), (5, 7), (5, 11), (7, 13), (5, 7, 11))
    for primes in cases:
        modulus = prod(primes)
        allowed = [x for x in range(modulus) if all(x % p >= p // 4 for p in primes)]
        assert len(allowed) == prod(p - p // 4 for p in primes)
        ordinary = Counter(x + y for x, y in product(allowed, repeat=2))
        cyclic = counts(allowed, modulus, 1)
        assert all(cyclic[x] == ordinary[x] + ordinary[x + modulus] for x in range(modulus))
        mod_energy = sum(v**2 for v in cyclic.values())
        local = (counts(range(p // 4, p), p, 1) for p in primes)
        assert mod_energy == prod(sum(v**2 for v in counter.values()) for counter in local)
        assert mod_energy <= 2 * sum(v**2 for v in ordinary.values())
    return len(cases)


def exchange_checks():
    # Every nonempty subset of a short integer interval. The reciprocal weights
    # are normalized local products. The finite theorem permits any positive ratio.
    masks = {5: (3,), 11: (1, 7), 13: (0, 2, 8)}
    plus = {p: norm(o, p, 1) for p, o in masks.items()}
    minus = {p: norm(o, p, -1) for p, o in masks.items()}
    labels = 0
    for size in range(1, 8):
        for points in combinations(range(7), size):
            f = {x: (2 * x + size) % 5 + 1 for x in points}
            energy = 0
            totals = [Counter() for _ in range(4)]
            for a, b, c in product(points, repeat=3):
                d = a + b - c
                if d not in f:
                    continue
                labels += 1
                h, m = a - c, a + b
                z = prod(minus[p][h % p] / plus[p][m % p] for p in masks)
                index = ((a, b), (c, d), (a, c), (b, d))
                costs = (z, z, 1 / z, 1 / z)
                level = f[a] * f[b] * f[c] * f[d]
                energy += level
                assert 4 * level <= sum(w * f[x]**2 * f[y]**2
                                         for w, (x, y) in zip(costs, index))
                for table, xy, w in zip(totals, index, costs):
                    table[xy] += w
            k = max(max(table.values()) for table in totals)
            assert energy <= k * sum(y**2 for y in f.values())**2
    return labels


def matrix_check(p, omega):
    """Use a positive integer test vector, without approximating an eigenvalue."""
    good = set(range(p)) - set(omega)
    theta = Q(len(omega), p)
    beta = 1 - theta
    energy = sum(c**2 for c in counts(omega, p, 1).values())
    excess = Q(energy, p**3) - theta**4
    assert 0 <= excess <= theta**3
    vertices = list(product(range(4), good, good))
    index = {v: i for i, v in enumerate(vertices)}
    edges = []
    for a, b, c in product(good, repeat=3):
        d = (a + b - c) % p
        if d in good:
            kinds = ((a, b), (c, d), (a, c), (b, d))
            edges.append(tuple(index[(k,) + uv] for k, uv in enumerate(kinds)))
    size = len(vertices)
    scale = 4 * p * beta**2

    def apply(v):
        # Integer matrix sum_Q chi_Q chi_Q^T = (4 p beta^2) L.
        result = [0] * size
        for row in edges:
            s = sum(v[i] for i in row)
            for i in row:
                result[i] += s
        return result

    # The constant direction and its residual.
    ones = [1] * size
    rows = apply(ones)
    assert sum(rows) / (size * scale) == 1 + excess / beta**4
    assert sum((x / scale - 1)**2 for x in rows) / size <= excess / beta**6
    for x, y, z in product(range(p), repeat=3):
        if x or y or z:
            assert sum((z == 0, x == y, y == 0, (x + z) % p == 0)) <= 2

    # Coordinatewise comparison on a positive vector bounds the top eigenvalue.
    v = rows
    for _ in range(8):
        v = apply(v)
    mv = apply(v)
    bound = scale * (1 + 54 * excess)
    assert all(x <= bound * y and y > 0 for x, y in zip(mv, v))

    # Perform the sieve reweighting on legal completions of each fixed pair.
    slots = [[] for _ in range(size)]
    for row in edges:
        total = sum(v[i] for i in row)
        assert total**4 >= 4**4 * prod(v[i] for i in row)
        for i in row:
            slots[i].append(total)
    t = Q(min(v), max(v))
    for i, values in enumerate(slots):
        assert p - 2 * len(omega) <= len(values) <= p
        low = min(values)
        b = Q(low, 4 * v[i])
        u = Q(len(values), p)
        # The quantities at illegal residues are zero.
        gmean = Q(sum(values) - len(values) * low, p * low)
        assert Q(low, max(values)) >= t**2
        assert b * (u + gmean) == Q(mv[i], 4 * p * v[i])
        assert b * (u + gmean) <= beta**2 * (1 + 54 * excess)
    return size


def matrix_checks():
    cases = [(2, ()), (3, ()), (5, (0,)), (7, (1,)), (11, (1, 4)),
             (13, (0, 1, 2)), (13, (2, 3, 8)), (17, (1, 3, 6, 12)),
             (19, (0, 2, 4, 8)), (23, (1, 2, 7, 11, 14))]
    return sum(matrix_check(p, omega) for p, omega in cases)


def truncation_checks():
    # Test the powerset expansion and its truncation on a complete period.
    masks = {5: (0,), 7: (1,), 11: (1, 4), 13: (2, 3, 8)}
    primes = tuple(masks)
    modulus = prod(primes)
    l = {p: p.bit_length() for p in primes}
    subsets = [t for k in range(5) for t in combinations(primes, k)]
    cases = 0
    for sign, label, tau in product((1, -1), (0, 1, 12), (1, -1)):
        cases += 1
        legal, g = {}, {}
        for p, omega in masks.items():
            good = set(range(p)) - set(omega)
            legal[p] = {x for x in good if (sign * (label - x)) % p in good}
            rho = counts(omega, p, tau)
            # Weight of a shifted correlation, set to zero on illegal residues.
            g[p] = {x: Q(rho[(x + 2) % p], p - 2 * len(omega)) for x in legal[p]}
        bound = sum(max(v / (1 + v) for v in g[p].values()) * l[p] for p in primes)
        cutoff = max(1, 2 * bound)
        assert cutoff < sum(l.values())
        costs = {t: sum(l[p] for p in t) for t in subsets}
        points = [x for x in range(modulus) if all(x % p in legal[p] for p in primes)]
        totals = Counter()
        for x in points:
            a = {p: g[p][x % p] for p in primes}
            expansion = {t: prod(a[p] for p in t) for t in subsets}
            full = prod(1 + a[p] for p in primes)
            assert full == sum(expansion.values())
            moment = sum(a[p] / (1 + a[p]) * l[p] for p in primes)
            assert full * moment == sum(costs[t] * expansion[t] for t in subsets)
            assert full <= 2 * sum(expansion[t] for t in subsets if costs[t] <= cutoff)
            totals.update(expansion)
        for t in subsets:
            assert totals[t] == prod(sum(g[p].values()) if p in t else len(legal[p])
                                     for p in primes)
    return cases


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without optimization to keep assertions enabled.")
    print("Forbidden residue placements", local_checks())
    print("Full periods", period_checks())
    print("Ordered quadruples across 127 sets", exchange_checks())

    print("Ordered pair vertices in 10 local matrices", matrix_checks())
    print("Product expansions with an additive cutoff", truncation_checks())
