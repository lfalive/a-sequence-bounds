"""Small independent checks of the finite inequalities, using exact arithmetic."""
from fractions import Fraction as Q
from itertools import permutations, product
from math import gcd


def intervals(s, step):
    l = 0
    for j in range(s):
        assert 2*l == j*step*2**j
        u = l + step*2**j
        yield l, u
        l += u
    assert 2*l == s*step*2**s


def subset_sums(xs):
    sums = {0}
    for x in xs:
        sums |= {x + t for t in sums}
    return sums


def finite():
    for s in range(1, 301):
        b, t = 32*s**5*2**s, 2*s*s*2**s
        assert (3**(s-1) > b+1) == (s >= 63)
        d = 8*b+1
        assert 4*s*t*t*(d+2)**2 <= (b+1)*2**(s-1)*d*d
        boxes = list(intervals(s, d))
        assert all((u-l)*(v-r) == d*d*2**(s-1)
                   for (l, u), (r, v) in zip(boxes, reversed(boxes)))
    for s in range(1, 5):
        for xs in product(range(1, 9), repeat=s):
            sums = subset_sums(xs)
            diff = {x-y for x in sums for y in sums if x > y}
            assert 2*len(diff) <= 3**s-1
        for xs in product(*(range(l+1, u+1) for l, u in intervals(s, 1))):
            assert len(subset_sums(xs)) == 2**s
    # Invertible affine maps, either sign of the cardinality difference.
    p, s = 541, 4
    upper = sum(b for _, b in intervals(s, 1))
    assert 4*s*(upper+1) <= p
    good = [b for b in range(p)
            if all(upper < h*b % p < p-upper for h in range(1, s+1))]
    assert 2*len(good) >= p
    for b in good:
        for a in (1, 2, 37):
            for js in product(*(range(l+1, u+1) for l, u in intervals(s, 1))):
                xs = [(z-b)*pow(a, -1, p) % p for z in js]
                assert len(subset_sums(xs)) == 2**s
    print("Opposite intervals, difference count, crossover and intercepts passed")


def hall():
    for s in range(1, 4):
        for entries in product(range(3), repeat=s*s):
            if any(all(entries[s*j+p[j]] > 0 for j in range(s))
                   for p in permutations(range(s))):
                continue
            for mu in (Q(1), Q(1, 2), Q(3, 2)):
                ds = [v-mu for v in entries]
                cost = (sum(v*v for v in ds)
                        + sum(sum(ds[i::s])**2 for i in range(s))
                        + sum(sum(ds[i:i+s])**2 for i in range(0, s*s, s)))
                assert (s+1)*cost >= s**3*mu*mu
    print("Hall obstruction for all ternary matrices through order three passed")


def preimage(a, box):
    l, u = box
    return [((i+lo)/a, (i+hi)/a)
            for i in range(a) for lo, hi in [(l, u), (1-u, 1-l)]]


def overlap(A, B):
    total = Q(0)
    i = j = 0
    while i < len(A) and j < len(B):
        l, u = A[i]
        r, v = B[j]
        total += max(0, min(u, v)-max(l, r))
        if u < v:
            i += 1
        else:
            j += 1
    return total


def covariance():
    count = 0
    for s in (4, 7):
        for T in (Q(1, 4*s), Q(s, s+1)):
            boxes = list(intervals(s, T/(s*2**(s-1))))
            assert sum(u for l, u in boxes) == T
            cache = {(a, j): preimage(a, box) for j, box in enumerate(boxes)
                     for a in range(1, 9)}
            for a, b in permutations(range(1, 9), 2):
                m, n = a//gcd(a, b), b//gcd(a, b)
                for j, (l, u) in enumerate(boxes):
                    for h, (r, v) in enumerate(boxes):
                        p = overlap(cache[a, j], cache[b, h])
                        W, V = 2*(u-l), 2*(v-r)
                        assert p <= W*V+2*min(W/m, V/n)
                        if p > 0 and n*u+m*v < 1:
                            assert n*l <= m*v and m*r <= n*u
                        count += 1
    print(f"Exact signed-arc intersections passed for {count} configurations")


if __name__ == "__main__":
    finite()
    hall()
    covariance()
