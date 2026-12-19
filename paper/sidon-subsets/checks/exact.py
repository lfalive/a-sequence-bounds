"""Check the modular construction and the finite integer examples."""
from fractions import Fraction
from itertools import combinations_with_replacement
from math import ceil, isqrt


def prime(p):
    return p > 1 and all(p % d for d in range(2, isqrt(p) + 1))


def bound(n, p):
    assert prime(p)
    m = p * (p - 1)
    return (p - 1) * (Fraction(n, 2 * m) - Fraction(n * (n - 1), 8 * m**2))


def check_cyclic(p):
    for g in range(1, p):
        powers = [pow(g, i, p) for i in range(p - 1)]
        if len(set(powers)) == p - 1:
            break
    else:
        raise AssertionError(p)
    m = p * (p - 1)
    marks = [(p * i - (p - 1) * x) % m for i, x in enumerate(powers)]
    assert all(z % p == powers[i] and z % (p - 1) == i for i, z in enumerate(marks))
    sums = {(x + y) % m for x, y in combinations_with_replacement(marks, 2)}
    assert len(sums) == m // 2


if __name__ == "__main__":
    for p in range(2, 200):
        if prime(p):
            check_cyclic(p)
    for n, p in [(100, 11), (10_000, 89), (1_000_000, 877)]:
        print(n, p, ceil(bound(n, p)))
