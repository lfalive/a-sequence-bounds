"""Exact finite checks for Sections 10–15. Run with Python 3.10 or later."""

from collections import Counter
from itertools import combinations, combinations_with_replacement, permutations, product
from math import gcd


def check_factor():
    """Each adjoined prime factor makes its configuration sum to four."""
    count = 0
    for p in (5, 7, 11, 13):
        for m in range(1, 5):
            for ell, z in product(range(m + 1), range(p)):
                f = (1 - ell * z * pow(m, -1, p)) % p
                assert (m * f + ell * z) % p == m
                count += 1
    return count


def check_labels():
    """Check pure/mixed separation and the four-coordinate multiplicities."""
    count = 0
    for p in (3, 5, 7, 11):
        diffs = {((a - b) % p, (a * a - b * b) % p)
                 for a, b in permutations(range(p), 2)}
        assert diffs == set(product(range(1, p), range(p)))
        for mask in range(1, (1 << p) - 1):
            labels = []
            for a in range(p):
                # The fifth coordinate tests the case c(w)=c'(w)=1, w=0.
                if mask >> a & 1:
                    labels.append((a, a * a, 1 + a % 3, 0, 1))
                else:
                    labels.append((-a, -a * a, 0, 1 + (2 * a) % 3, -1))
            moduli = (p, p, 4, 4, 5)
            sums = [tuple((x + y) % d for x, y, d in zip(u, v, moduli))
                    for u, v in combinations_with_replacement(labels, 2)]
            assert len(set(sums)) == len(sums)
            assert max(Counter(x[:-1] for x in sums).values()) <= 2
            differences = [tuple((x - y) % d for x, y, d in zip(u, v, moduli[:4]))
                           for u, v in permutations(labels, 2)]
            assert (0,) * 4 not in differences
            assert max(Counter(differences).values()) <= 4
            count += 1
    return count


def check_offsets():
    """Given the two projected targets and the indicated value, recover V."""
    count = 0
    for p in (5, 7):
        field = range(p)

        def diff(a, b, v=(0, 0)):
            return (a - b + v[0]) % p, (a * a - b * b + v[1]) % p

        table = {}
        for a, b, c, d in permutations(field, 4):
            for v in product(field, repeat=2):
                targets = diff(a, b, v), diff(c, d, v)
                # Left minus left, right minus right and left plus right.
                for kind, z in enumerate((diff(a, c), diff(d, b), diff(a, d, v))):
                    assert table.setdefault((targets, kind, z), v) == v
                    count += 1
    return count


def check_centres():
    """Count arcs exactly on a grid including all breakpoints."""
    count = 0
    h = 8
    for b in range(2, 10):
        for j in range(2 * b * h):
            # C=j/(2bh). Test theta at the midpoint of each of 2bh cells.
            t = (j + h // 2) // h
            distance = abs(j - t * h)
            if 2 * distance == h:
                continue
            good = Counter()
            for a in range(2 * b * h):
                x, y = 2 * j + 2 * a + 1, 2 * j - 2 * a - 1
                rx, ry = ((z + 2 * h) // (4 * h) for z in (x, y))
                if abs(x - 4 * h * rx) < h and abs(y - 4 * h * ry) < h:
                    assert rx + ry == t
                    good[rx % b, ry % b] += 1
            for left in range(b):
                assert good[left, (t - left) % b] == h - 2 * distance
                count += 1
    return count


def check_joint_arcs():
    """Two arbitrary arcs of equal length with endpoints on a 1/d grid."""
    d = 7
    count = 0
    values = [i for i in range(-8, 9) if i]
    for a, c in product(values, repeat=2):
        if gcd(a, c) != 1:
            continue
        t = max(abs(a), abs(c))
        # Every inverse-image boundary is a multiple of 1/n.
        n = d * abs(a * c)
        cells = Counter(((a * (2 * i + 1) * d // (2 * n)) % d,
                         (c * (2 * i + 1) * d // (2 * n)) % d) for i in range(n))
        for x, y in product(range(d), repeat=2):
            for length in range(1, d):
                hits = sum(value for (u, v), value in cells.items()
                           if (u - x) % d < length and (v - y) % d < length)
                assert hits * d * d * t <= n * length * (length * t + d)
                count += 1
    return count


def check_intercepts():
    """An eighth grid tests boundary and interior cases of the axis test."""
    count = 0
    for q in range(2, 26):
        for kappa, shift in product(range(-3, 4), range(8 * q)):
            u = 2 * kappa - 1
            offsets = ((4 * u * j + shift) % (8 * q) for j in range(2 * q))
            hits = sum(min(x, 8 * q - x) < 6 for x in offsets)
            assert hits <= 4 * gcd(u, 2 * q)
            count += 1
    return count


def check_avoidance():
    """Use all pairs and triples of four independent eight-valued variables."""
    rows = range(4)
    events = [set(t) for n in (2, 3) for t in combinations(rows, n)]
    total = 8 ** len(rows)
    mass = [total // 8 ** len(t) for t in events]
    assert all(16 * sum(m for t, m in zip(events, mass) if i in t) < total
               for i in rows)
    masks = Counter()
    for x in product(range(8), repeat=len(rows)):
        # An event occurs when every variable in its support is zero.
        masks[sum(1 << j for j, t in enumerate(events) if all(x[i] == 0 for i in t))] += 1
    g = [sum(v for bad, v in masks.items() if not (bad & s))
         for s in range(1 << len(events))]
    assert g[0] == total and g[-1] > 0
    count = 0
    for s, gs in enumerate(g):
        for i, t in enumerate(events):
            if s >> i & 1:
                smaller = s ^ (1 << i)
                separated = sum(1 << j for j, u in enumerate(events)
                                if smaller >> j & 1 and t.isdisjoint(u))
                assert gs * total >= g[smaller] * total - mass[i] * g[separated]
        sub = s
        while True:
            cost = sum(m for j, m in enumerate(mass) if (s ^ sub) >> j & 1)
            assert gs * total >= (total - 2 * cost) * g[sub]
            count += 1
            if sub == 0:
                break
            sub = (sub - 1) & s
    return count


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    for test in (check_factor, check_labels, check_offsets, check_centres,
                 check_joint_arcs, check_intercepts, check_avoidance):
        print(test.__name__, test())
