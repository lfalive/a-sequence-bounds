"""Small exact tests for Sidon selections of pairs with prescribed sums.

Run under Python 3.10 or newer. Only the standard library is used.
Finite tests do not bound the starting point of the asymptotic theorem.
"""
from collections import Counter
from itertools import combinations, combinations_with_replacement, product
from math import comb, isqrt


def subsets(values):
    for n in range(len(values) + 1):
        yield from combinations(values, n)


def differences(values):
    return Counter(x - y for x in values for y in values)


def sums(left, right):
    return Counter(x + y for x in left for y in right)


def energy(values):
    return sum(v * v for v in sums(values, values).values())


def off(values, test):
    r = differences(values)
    return sum(r[s - t] for s in test for t in test if s != t)


def check_incidence():
    """Check mixed second moments, including the active diagonal."""
    sets = list(subsets(range(-2, 3)))
    trials = 0
    for b in sets:
        r = differences(b)
        bound = max((v for d, v in r.items() if d), default=0)
        assert energy(b) <= (bound + 1) * len(b) ** 2
        for u in sets:
            x = off(b, u)
            assert x <= bound * len(u) ** 2
            for a in sets:
                m = len(a)
                p = sums(a, b)
                assert sum(v * v for v in p.values()) == sum(
                    v * r[d] for d, v in differences(a).items()
                )
                mass = sum(p[z] for z in u)
                active = Counter(z - y for z in u for y in b if z - y in a)
                assert sum(active.values()) == mass
                second = sum(v * v for v in active.values())
                assert mass**2 <= m * second <= m * (mass + x)
                assert mass <= m + isqrt(m * x)
                trials += 1
    return trials


def sidon(rows):
    """Compare sums of entries by position, including equal positions."""
    vals = [x for row in rows for x in row]
    pairs = combinations_with_replacement(vals, 2)
    return len({a + b for a, b in pairs}) == comb(len(vals) + 1, 2)


def four(rows):
    for x, y, z, w in product(*rows):
        if x + y == z + w or x + z == y + w or x + w == y + z:
            return True
    return False


def first_failure(rows):
    """The four test sizes in Section 4, on a complete graph."""
    targets = {sum(p) for p in rows}
    assert len(targets) == len(rows)
    if any(2 * x in targets for p in rows for x in p):
        return 1
    for p, q in combinations(rows, 2):
        i, j = sum(p), sum(q)
        for x, y in product(p, q):
            if (x == y or 3 * x == i + y or 3 * y == j + x
                    or 2 * (x + y) == i + j or x + y in targets):
                return 2
    for p in rows:
        i = sum(p)
        for q, r in combinations((a for a in rows if a != p), 2):
            for x, y, z in product(p, q, r):
                if 2 * x == y + z or 2 * x + y == i + z or 2 * x + z == i + y:
                    return 3
    if any(four(s) for s in combinations(rows, 4)):
        return 4
    return 0


def check_collisions():
    counts = Counter()
    for ground in (range(-2, 7), (1, 2, 4, 8, 16, 32, 64, 128),
                   (1, 2, 4, 5, 16, 32, 64, 128)):
        candidates = list(combinations_with_replacement(ground, 2))
        for h in range(1, 5):
            for rows in combinations(candidates, h):
                if len(set(map(sum, rows))) != h:
                    continue
                kind = first_failure(rows)
                assert (kind == 0) == sidon(rows), rows
                counts[kind] += 1
    assert all(counts[j] for j in range(5))
    return [counts[j] for j in range(5)]


def signed(row):
    x, y = row
    return x, -x, y, -y


def check_windows():
    """Four-row windows. Repeated targets at distance four are legal."""
    h, k = 4, 7
    targets = (42, 48, 53, 57) * 2
    rows = range(len(targets))
    lists = {
        i: tuple((x + i, targets[i] - (x + i)) for x in (-1, 0, 2, 8, 14))
        for i in rows
    }
    neighbourhood = {i: {j for j in rows if abs(i - j) < h} for i in rows}
    loads, thresholds, forbidden, extensions = {}, {}, set(), Counter()
    for i, j in combinations(rows, 2):
        if j not in neighbourhood[i]:
            continue
        assert targets[i] != targets[j]
        common = neighbourhood[i] & neighbourhood[j]
        labels = [column for a in common for column in zip(*map(signed, lists[a]))]
        entries = [value for column in labels for value in column]
        f = sums(entries, entries)
        assert all(f[-u] == v for u, v in f.items())
        # In this small test, choose the threshold directly from the loads.
        theta = sorted(f.values(), reverse=True)[k-1] + 1
        hot = {u for u, v in f.items() if v >= theta}
        assert len(hot) < k
        loads[i, j], thresholds[i, j] = f, theta
        for a in zip(*map(signed, lists[i])):
            for b in zip(*map(signed, lists[j])):
                mass = sum(x + y in hot for x, y in product(a, b))
                assert mass <= len(a) + isqrt(len(a) * off(b, hot))
        for left, right in product(lists[i], lists[j]):
            if any(x + y in hot for x, y in product(signed(left), signed(right))):
                forbidden.add((i, j, left, right))

    removed = kept = 0
    for start in range(len(rows) - h + 1):
        clique = range(start, start + h)
        for choices in product(*(lists[i] for i in clique)):
            if not four(choices):
                continue
            fixed = [(i, j, choices[i - start], choices[j - start])
                     for i, j in combinations(clique, 2)]
            if any(p in forbidden for p in fixed):
                removed += 1
                continue
            extensions.update(fixed)
            kept += 1
    for (i, j, left, right), n in extensions.items():
        degrees = [loads[i, j][-x-y] for x, y in product(signed(left), signed(right))]
        assert n <= sum(degrees) < 16 * thresholds[i, j]
    assert kept and removed and forbidden
    return len(forbidden), removed, kept, max(extensions.values())


def check_obstruction():
    trials = 0
    for n in (2, 3, 4):
        k, big = 4 * n, n * n
        b = tuple(3**a for a in range(n))
        y = range(n)
        whole = tuple(1 + 2 * (2 * n * u + v) for u in b for v in y)
        assert len(set(whole)) == big
        assert energy(whole) == energy(b) * energy(y) <= 2 * n**5
        base = 2 * max(whole) + 2
        targets = {base + 2 * j for j in range(1, k + 1)}
        for j in range(n + 1, 3 * n + 1):
            for u, v, w in product(b, y, y):
                x = 1 + 2 * (2 * n * u + v)
                other = base + 2 * j - (1 + 2 * (2 * n * u + w))
                assert x + other in targets
        totals = Counter()
        for a in subsets(whole):
            totals[len(a)] += energy(a)
            trials += 1
        for m in range(1, big + 1):
            assert totals[m] * k**3 <= comb(big, m) * (6 * m**2 * k**3 + 128 * m**4)
    return trials


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    print("Incidence tests", check_incidence())
    print("Collision tests by first failure (0 means success)", check_collisions())
    print("Window tests (pairs forbidden, removed, kept, max codegree)", check_windows())
    print("Subsets in obstruction tests", check_obstruction())
