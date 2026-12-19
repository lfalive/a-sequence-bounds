"""Finite checks for Sections 10--15. Python 3.10+, standard library only."""

from itertools import combinations, combinations_with_replacement, product
from math import isqrt
from random import Random


def prime(p):
    return p > 1 and all(p % x for x in range(2, isqrt(p) + 1))


def marks(p):
    """Construct the graph of powers, in cyclic coordinates."""
    assert prime(p)
    g = next(u for u in range(2, p)
             if len({pow(u, j, p) for j in range(p - 1)}) == p - 1)
    n = p * (p - 1)
    points = [x for x in range(n) if x % p == pow(g, x, p)]
    assert len(points) == p - 1
    assert {(x - y) % n for x in points for y in points if x != y} == {
        a for a in range(n) if a % p and a % (p - 1)
    }
    return points


def enough(h, p, k):
    return (h <= k < p and
            h*p*k*(p-1-k) < (p-1)**2 * (k+1-h) * (k+2-h))


def moments(p):
    """Check every possible occupied set for the small primes 3 and 5.

    Iterate by adding or removing one cell. Update the translate counts
    directly from the incidences, and the coordinate counts separately.
    """
    n = p * (p - 1)
    points = marks(p)
    counts = [0]*n
    a, b = [0]*(p-1), [0]*p
    total = pairs = sa = sb = m = 0
    for i in range(1 << n):
        if i == 0:
            assert sum(counts) == sum(x*x for x in counts) == 0
            continue
        bit = i & -i
        c = bit.bit_length() - 1
        step = 1 if (i ^ (i >> 1)) & bit else -1
        m += step
        for x in points:
            t = (c - x) % n
            total += step
            pairs += 2*step*counts[t] + 1
            counts[t] += step
        u, v = c % (p-1), c % p
        sa += 2*step*a[u] + 1
        sb += 2*step*b[v] + 1
        a[u] += step
        b[v] += step
        assert total == m*(p-1)
        assert pairs == m*m + p*m - sa - sb
        if m % p == 0:
            k = m // p
            assert (pairs - n*k*k)*(p-1)**2 <= n*p*k*(p-1-k)
            assert (pairs - n*k*k)*p*(p-1) <= n*(p+1)*k*(p-1-k)
            for h in range(2, k+1):
                if enough(h, p, k):
                    assert h * sum(x < h for x in counts) < n
    print(f'p={p}: {1 << n} occupied sets checked')


def check_windows(h, p):
    """Test finite lists, representatives and actual circular gaps."""
    rng = Random(h*1000 + p)
    n = p * (p-1)
    k = next(j for j in range(h, p) if enough(h, p, j))
    points = marks(p)
    if (h, p) == (32, 41):
        assert k == 39
    if (h, p) == (32, 67):
        assert k == 51
    trans = [[(t + a) % n for a in points] for t in range(n)]
    # Test all three choices of width, including the boundary L=2w-1.
    for w, scale in [(1, 1), (h, 4*h), (h+1, 2*h+1)]:
        mod = 3*scale*n
        used, z = [], []
        for block in range(6):
            rows = [set(rng.sample(range(n), p*k)) for _ in range(h)]
            start = rng.randrange(n)
            t = next((start+j) % n for j in range(n)
                     if all(len(row.intersection(trans[(start+j) % n])) >= h
                            for row in rows))
            for row in rows:
                chosen = next(a for a in points if (t+a) % n in row
                              and a not in used[-(h-1):])
                used.append(chosen)
                offset = rng.choice([0, w-1, rng.randrange(w)])
                z.append(scale*((block % 2) + 3*((t+chosen) % n)) + offset)
                if len(z) >= h:
                    window = z[-h:]
                    sums = sorted((x+y) % mod for x, y in
                                  combinations_with_replacement(window, 2))
                    gaps = [y-x for x, y in zip(sums, sums[1:] + [sums[0]+mod])]
                    assert min(gaps) >= scale - 2*(w-1)
    print(f'H={h}, p={p}, k={k}: {3*(5*h+1)} windows checked')


def stable(entries, mod, t):
    for moves in product(range(t+1), repeat=len(entries)):
        z = [x + y for x, y in zip(entries, moves)]
        sums = {(x+y) % mod for x, y in combinations_with_replacement(z, 2)}
        if len(sums) != len(z)*(len(z)+1)//2:
            return False
    return True


def stability(h, t):
    """Test the modulus bound without using the short-gap proof."""
    base = (2*t+1)*(h*(h-1)+1)-2*h*t
    # Sort and translate the unperturbed entries to include zero.
    count = 0
    for m in range(h, base+2*t):
        if m >= base + (2*t if m % 2 == 0 else 0):
            continue
        for tail in combinations(range(1, m), h-1):
            assert not stable((0, *tail), m, t)
            count += 1
    print(f'H={h}, T={t}: {count} normalized sets below the bound')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled.')
    for p in [3, 5]:
        moments(p)
    for h, p in [(2, 3), (3, 7), (5, 11), (8, 29), (32, 41), (32, 67)]:
        check_windows(h, p)
    for h in [2, 3]:
        for t in range(1, 5):
            stability(h, t)
    stability(4, 1)
    assert stable((0, 3), 7, 2)
