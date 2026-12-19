"""Exact small checks for Sidon erasures in several prime-pair graphs.

Run with the Python standard library. Nothing is fetched or written.
"""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import gcd, prod


def subsets(points):
    for k in range(len(points) + 1):
        yield from combinations(points, k)


def sidon(points):
    gaps = [y - x for x, y in combinations(sorted(points), 2)]
    return len(gaps) == len(set(gaps))


def finite():
    tested = 0
    for a in subsets(range(7)):
        if not sidon(a):
            continue
        for first in subsets(a):
            second = tuple(x for x in a if x not in first)
            for b in subsets(range(4)):
                if not b:
                    continue
                reps = [Counter(x + y for x in s for y in b) for s in (first, second)]
                errors = [sum(n * (n - 1) for n in r.values()) for r in reps]
                assert sum(errors) <= len(b) * (len(b) - 1)
                for s, r, e in zip((first, second), reps, errors):
                    h = len(s) * len(b)
                    assert h**2 <= len(r) * (e + h)
                # The minimal majorant is the maximum weight over available blocks.
                support = set(reps[0]) | set(reps[1])
                for u, v in product(range(3), repeat=2):
                    mass = u * len(first) + v * len(second)
                    volume = sum(max(u if z in reps[0] else 0,
                                     v if z in reps[1] else 0)**2 for z in support)
                    assert (len(b) * mass)**2 <= volume * len(b) * (len(b) - 1 + len(a))
                    tested += 1
    return tested


def local():
    tested = 0
    for i in range(1, 5):
        primes = (2, 3, 5, 7)[:i]
        modulus = prod(primes)
        for n in range(4, 202, 2):
            allowed = sum(gcd(x * (n - x), modulus) == 1 for x in range(modulus))
            expected = prod(p - (1 if n % p == 0 else 2) for p in primes)
            assert allowed == expected
            tested += 1
    return tested


def allocation():
    # Directly average all choices of the target receiving each shared endpoint.
    primes = {p for p in range(5, 61) if all(p % j for j in range(2, p))}
    hit = [{p for p in primes if p < n - p and n - p in primes} for n in (36, 42, 48)]
    memberships = {x: [i for i, s in enumerate(hit) if x in s] for x in set.union(*hit)}
    choices = list(product(*memberships.values()))
    for i, s in enumerate(hit):
        assert s
        mean = Q(sum(outcome.count(i) for outcome in choices), len(choices))
        expected = sum(Q(1, len(memberships[x])) for x in s)
        denominator = sum(len(s & t) for t in hit)
        assert mean == expected >= Q(len(s)**2, denominator)
    return len(choices)


def optimum():
    # Three cells in each support, with one shared cell. Scale weights freely.
    def quotient(u, v):
        volume = 2 * u**2 + 2 * v**2 + max(u, v)**2
        return Q((5 * u + 2 * v)**2, volume)

    assert quotient(1, 1) == Q(49, 5)
    assert quotient(5, 3) == Q(31, 3)
    best = max(quotient(u, v) for u, v in product(range(51), repeat=2) if u or v)
    assert best == quotient(5, 3)
    return best


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without optimization to keep assertions enabled.")
    print("Finite weighted tests", finite())
    print("Residue tests", local())
    print("Endpoint allocations", allocation())
    print("Best squared quotient in the example", optimum())
