"""Exact small cases for signed projections, decoding and insertion (stdlib)."""
from itertools import combinations_with_replacement as pairs, product
from math import gcd, isqrt, prod


def first_prime(n):
    while True:
        n += 1
        if all(n % d for d in range(2, isqrt(n) + 1)):
            return n


def rounding():
    # Use a grid of odd denominator and arbitrary signed integer lifts.
    m, denominator = 35**2, 97
    trials = 0
    for a, c in [(3, 7), (-9, 0), (41, -16)]:
        pool = []
        for y in range(-20, 21):
            t = m * (a*y + c)
            v = (2*t + denominator) // (2*denominator)
            if 4*abs(t - v*denominator) < denominator:
                pool.extend((s*y, s, s*v) for s in (-1, 1))
        codes = [(x+y, s+t, u+v) for (x,s,u), (y,t,v) in pairs(pool, 2)]
        possible = {}
        for (x,s,u), (y,t,v) in product(codes, repeat=2):
            b, h = x-y, s-t
            vals = possible.setdefault((b,h), set())
            vals.add((u-v) % m)
            assert len(vals) <= 2
            assert abs(denominator*(u-v) - m*(a*b+c*h)) < denominator
            trials += 1
        assert possible[0,0] == {0}
    print("Signed rounding comparisons", trials)


def switching():
    # Both distinguished coordinates vanish on the changing component.
    primes = (3, 5, 7)
    mods = [q*q for q in primes]
    m = prod(mods)
    idempotents = [m//v * pow(m//v, -1, v) for v in mods]

    def lift(values):
        return sum(x*t for x, t in zip(values, idempotents)) % m

    trials = 0
    for j, v in enumerate(mods):
        for a, b, u, t in product(range(-5, 6), range(-5, 6), (1, 11), (2, 13)):
            assert gcd(u*t, m) == 1
            old, new = u*a*v, t*b*v
            left = lift(new if i < j else old for i in range(len(mods)))
            right = lift(new if i <= j else old for i in range(len(mods)))
            for z in range(22):
                target = lift(q*z for q in primes)
                remainder = (target-left) % m
                assert (remainder+right) % m == target
                trials += 1
    print("Common targets across a switch", trials)


def decode(centres, p, r):
    # All unordered pairs, including self-pairs and both signs in one row.
    z = {i: r[i]**2 % (2*p) for i in centres}
    assert len({r[i] % p for i in centres}) == len(centres)
    assert all((r[i]+r[j]) % p for i,j in pairs(centres, 2))
    seen = set()
    for (i,s), (j,t) in pairs(product(centres, (-1, 1)), 2):
        key = i+j, s+t, s*z[i]+t*z[j]
        assert key not in seen
        seen.add(key)
    return len(seen)


def short_intervals():
    trials = 0
    for ell in range(3, 18, 2):
        p = first_prime(2*ell)
        for start in range(-2*ell, 2*ell):
            centres = range(start, start+ell)
            r = {i: 1 + i % ell for i in centres}
            trials += decode(centres, p, r)
            for i, x, s in product(centres, range(-7, 8), (-1, 1)):
                assert i+s*(2*x-i) == 2*(x if s == 1 else i-x)
    print("Signed pair recoveries on short intervals", trials)


def compressed():
    # Large diameters, with no rounding ties. Work modulo 2p times D.
    trials = 0
    for step in (101, 10**6+3, 10**25+101):
        for n in range(3, 14):
            centres = [i*step - step//2 for i in range(n)]
            sums = {i+j for i,j in pairs(centres, 2)}
            diffs = {i-j for i,j in product(centres, repeat=2) if i != j}
            p = first_prime(6 * len({i-j for i,j in product(sums, repeat=2)}))
            D = first_prime(10*p)
            for a, c in product(range(1, D), range(D)):
                offsets = [a*d for d in diffs] + [a*s+2*c for s in sums]
                if all(D < 2*p*z % (p*D) < (p-1)*D for z in offsets):
                    break
            else:
                raise AssertionError("No valid affine labels on this grid")
            r = {i: (4*p*(a*i+c)+D)//(2*D) % (2*p) for i in centres}
            rs = {}
            for i, j in pairs(centres, 2):
                v = r[i] + r[j]
                assert rs.setdefault((i+j, v % 2), v % (2*p)) == v % (2*p)
            trials += decode(centres, p, r)
    print("Signed pair recoveries after compression", trials)


def sums(entries):
    return {a+b for a,b in pairs(entries, 2)}


def valid(entries, pending):
    values = sums(entries)
    return (2*len(values) == len(entries)*(len(entries)+1)
            and values.isdisjoint(2*i for i in pending))


def insertion():
    # Exhaust all old signed pairs in a small box. After discarding
    # auxiliary rows retain avoidance of every pending target.
    tests = 0
    for x, y in product(range(-8, 9), repeat=2):
        old = (x, 2-x, y, 4-y)
        if not valid(old, (3,4)):
            continue
        # At row 3 the pending target at row 4 must still be avoided.
        # Enumerate forbidden x by solving all affine equations.
        terms = [(0, t) for t in old] + [(1, 0), (-1, 6)]
        expressions = [(a+c, b+d) for (a,b),(c,d) in pairs(terms, 2)]
        banned = set()
        for (a,b), (c,d) in pairs(expressions+[(0,8)], 2):
            if (a,b) != (c,d) and a != c and (d-b) % (a-c) == 0:
                banned.add((d-b)//(a-c))
        assert len(set(expressions+[(0,8)])) == len(expressions)+1
        for z in range(-100, 101):
            assert (z not in banned) == valid(old+(z, 6-z), (4,))
            tests += 1
    assert tests
    print("Insertions tested with a pending target", tests)


if __name__ == "__main__":
    rounding()
    switching()
    short_intervals()
    compressed()
    insertion()
