"""Small exact checks for the prescribed-row extension, Sections 10--15.

Only the Python standard library is used. The interval and unit calculations
are exact. They do not test or supply an asymptotic probability estimate.
"""

from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb, gcd, prod


def obstruction():
    """Check the cubic family of excluded entries and the old Sidon condition."""
    cases = 0
    for d in range(3, 23):
        marks = [4**i for i in range(1, d + 1)]
        sums = {a + b for a, b in combinations_with_replacement(marks, 2)}
        assert len(sums) == d * (d + 1) // 2
        banned = {a + b - c for a, b in combinations(marks, 2)
                  for c in marks if c not in (a, b)}
        assert len(banned) == 3 * comb(d, 3)
        assert not banned.intersection(marks)
        cases += len(banned)
    return cases


def embed(v, qlist, extra):
    """Section 12. Compute lambda(v) by the Chinese remainder theorem."""
    m = prod(qlist)**2 * extra
    result = 0
    for q in qlist:
        d = m // (q*q)
        result += q*v * d * pow(d, -1, q*q)
    return result % m


def change():
    """Check a simultaneous change of one projection and one target component."""
    count = 0
    qs, extra = (3, 5, 7), 11
    Q = prod(qs)
    m, D = Q*Q*extra, Q*extra
    shifts = [embed(x, qs, extra) for x in range(Q)]
    assert set(shifts) == set(range(0, m, D))
    for a in range(1, Q):
        if gcd(a, Q) != 1:
            continue
        for q in qs:
            n = q*q
            # Keep the other CRT components of the target and the projection.
            for a2 in range(a % (Q//q), Q, Q//q):
                if gcd(a2, Q) != 1:
                    continue
                for r in range(1, 9):
                    z = r*r % 38
                    y, y2 = shifts[a*z % Q], shifts[a2*z % Q]
                    assert (y2-y) % (m//n) == 0
                    for c in (1, 2, m-1):
                        new_v = pow(c, -1, n)*(y2-y) % n
                        old_contribution = n*(3*r+a) % m
                        new_contribution = (old_contribution+y2-y) % m
                        assert old_contribution % n == 0
                        assert new_contribution % n == c*new_v % n
                        assert (new_contribution-old_contribution) % (m//n) == 0
                        assert (y-old_contribution) % m == (y2-new_contribution) % m
                        count += 1
    return count


def arcs(a, v, m, scale):
    """Disjoint arcs with |m*a*theta-v| < 1 modulo m.

    In units of 1/(m*scale) all endpoints are integers. Endpoints have
    measure zero, so half-open intervals give the same lengths.
    """
    period = m*scale
    width = scale // abs(a)
    first = (v if a > 0 else -v) * width
    for i in range(abs(a)):
        low = (first+i*m*width-width) % period
        high = low + 2*width
        yield low, min(period, high)
        if high > period:
            yield 0, high-period


def overlap(a, f, x, y, m):
    scale = abs(a*f)
    left = list(arcs(a, x, m, scale))
    right = list(arcs(f, y, m, scale))
    return sum(max(0, min(v,t)-max(u,s))
               for u, v in left for s, t in right)


def dependent():
    """Enumerate all label triples for small p and several residual offsets."""
    qs, extra = (5, 23), 3
    Q, p, ell = prod(qs), 19, 8
    m, D = Q*Q*extra, Q*extra
    assert p > 2*ell and Q > 4*p and D > 4*ell
    units = [a for a in range(Q) if gcd(a, Q) == 1]
    tag = [embed(x, qs, extra) for x in range(Q)]
    ratios = defaultdict(Counter)
    tests = nonempty = 0
    for r, s, t in permutations(range(1, ell+1), 3):
        g = gcd(r-s, r-t)
        a, f = (r-s)//g, (r-t)//g
        if abs(a) < abs(f):
            continue
        x = r*r % (2*p) - s*s % (2*p)
        y = r*r % (2*p) - t*t % (2*p)
        h = f*x-a*y
        assert h % p == (a*f*(f-a)*g*g) % p != 0
        ratios[a, f][abs(h)] += 1
        for c in (1, 2, 7):
            inv = pow(c, -1, m)
            # Include offsets forcing a hit as well as incompatible pairs.
            for u, v in ((0, 0), (1, 2), (tag[x % Q], tag[y % Q]),
                         (tag[x % Q]-c*a, tag[y % Q]-c*f)):
                allowed = mass = 0
                for A in units:
                    w1 = (tag[A*x % Q]-u)*inv % m
                    w2 = (tag[A*y % Q]-v)*inv % m
                    size = overlap(a, f, w1, w2, m)
                    # Multiply the circle bound 2/(m*|a|) by m*|a*f|.
                    assert size <= 2*abs(f)
                    allowed += size > 0
                    mass += size
                    tests += 1
                assert allowed <= gcd(abs(h), Q)
                assert mass <= 2*abs(f)*gcd(abs(h), Q)
                nonempty += mass > 0
    assert nonempty > 0
    for (a, f), values in ratios.items():
        assert max(values) <= 4*p*abs(a)
        assert max(values.values()) <= 4*(4*p//abs(a)+1)
        assert sum(n*gcd(h, Q) for h, n in values.items()) <= 80*p*p*2**len(qs)
    return tests, len(ratios)


def graphs():
    """All graphs on five labels, all induced subsets on two copies per label."""
    k = 5
    edges = list(combinations(range(k), 2))
    count = 0
    for mask in range(1 << len(edges)):
        chosen = [pair for j, pair in enumerate(edges) if mask >> j & 1]
        deg = Counter(v for pair in chosen for v in pair)
        forks = sum(d*(d-1) for d in deg.values())
        rho = 1
        while rho**3 < forks:
            rho += 1
        # Equal labels are in corresponding positions of consecutive blocks.
        # A subset is determined for this count by the multiplicities.
        for n in product(range(3), repeat=k):
            distinct = sum(v != 0 for v in n)
            compressed = 2*sum(1 for i,j in chosen if n[i] and n[j])
            actual = 2*sum(n[i]*n[j] for i,j in chosen)
            assert compressed <= 2*rho*distinct
            assert actual <= 4*compressed <= 8*rho*sum(n)
            count += 1
    return count


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    print("Forbidden entries:", obstruction())
    print("Transition identities:", change())
    print("Exact interval intersections and ratios:", dependent())
    print("Graph and multiplicity profiles:", graphs())
