"""Small finite checks for Binary cubes in sets sifted by odd primes."""
from fractions import Fraction as Q
from itertools import product
from math import gcd, isqrt, prod


def prime(n):
    return n > 1 and all(n % i for i in range(2, isqrt(n) + 1))


def mean_cosine15(w):
    # Exact real part of (1/8) sum over ±{1,2,4,8}.
    # For nonunits the nonzero residues of the smaller modulus
    # are attained with equal multiplicity.
    orbit = [(sign * j * w) % 15 for j in (1, 2, 4, 8) for sign in (-1, 1)]
    order = 15 // gcd(w, 15)
    if order == 1:
        assert orbit == [0] * 8
        return Q(1)
    units = [15 // order * j for j in range(order) if gcd(j, order) == 1]
    assert sorted(orbit) == sorted(units * (8 // len(units)))
    return Q(1 if order == 15 else -1, len(units))


def check_phase():
    values = [mean_cosine15(w) for w in range(15)]
    worst = Q(0)
    for abc in product(range(15), repeat=3):
        if abc == (0, 0, 0):
            continue
        a, b, c = abc
        s = [a*u+b*v+c*u*v for u, v in product([-1, 1], repeat=2)]
        diff = [(x-y) % 15 for x in s for y in s]
        assert sum(bool(v) for v in diff) >= 6
        worst = max(worst, sum(values[v] for v in diff) / 16)
    assert worst == Q(43, 64)
    assert 43 < Q(20, 3)**2 and (8+Q(20, 3))/16 == Q(11, 12)
    assert 2*11**8 < 12**8 and 8**5 < 15**4
    # Chinese remaindering sends the pair of local frequencies to a
    # distinct residue modulo 15. Phases due to translation have modulus 1.
    spectrum = {(5*u+3*v) % 15: Q(2 if u == 0 else 1, 3)*Q(4 if v == 0 else 1, 5)
                for u in range(3) for v in range(5)}
    assert len(spectrum) == 15 and spectrum[0] == Q(8, 15)
    assert sum(spectrum.values()) == Q(32, 15)
    main = spectrum[0]**4
    K = sum(spectrum.values())**4-main
    lo, hi = Q(95385528, 10**8), Q(95385529, 10**8)
    a, b = Q(104427378, 10**8), Q(104427379, 10**8)
    assert 0 < 16*lo*lo-8 and (16*lo*lo-8)**2 < 43 < (16*hi*hi-8)**2
    assert a**16 < 2 < b**16 and b*hi < 1
    assert main+K*a**1603*lo**1600 > Q(1, 8)
    assert 31*1604 > 32*1003
    assert main+K*b**1604*hi**1601+Q(1, 2**1000) < Q(1, 8)
    print("Fourier mass 32/15, sufficient threshold b = 1604")
    for q in range(3, 128, 2):
        for a in range(1, q):
            assert any(4 * min(j, q-j) >= q
                       for j in (a*2**k % q for k in range(q.bit_length())))
    print("3,374 nonzero triples modulo 15, worst squared mean", worst)


def check_weights():
    omega = {3: {0}, 5: {2, 4}, 7: {0, 2}}
    periods = list(omega)
    modulus = prod(periods)
    masks = list(product([0, 1], repeat=len(periods)))
    divisors = [tuple(p for p, take in zip(periods, mask) if take) for mask in masks]
    h = {p: Q(len(v), p-len(v)) for p, v in omega.items()}
    for D in [2, 3, 5, 10, 15, 35, 105]:
        keep = [s for s in divisors if prod(s) <= D]
        G = sum(prod(h[p] for p in s) for s in keep)
        total = 0
        for x in range(modulus):
            chi = {p: (-1 if x % p in omega[p] else h[p]) for p in periods}
            W = Q(sum(prod(chi[p] for p in s) for s in keep), G)**2
            if all(x % p not in omega[p] for p in periods):
                assert W == 1
            total += W
        assert total * G == modulus
    print("7 square weights tested on all 105 residues")


def xors(xs):
    y = 0
    for x in xs:
        y ^= x
    return y


def count_two_ways(b, d, A):
    H = 2**b
    direct = sum(all((x ^ xors(h[i] for i in range(d) if u >> i & 1)) in A
                     for u in range(2**d))
                 for x in A for h in product(range(H), repeat=d))
    sets = [s for s in range(2**(d+1)) if s.bit_count() >= 3 and s.bit_count() % 2]
    assert len(sets) == 2**d - d - 1
    other = sum(all(xors(x[i] for i in range(d+1) if s >> i & 1) in A for s in sets)
                for x in product(A, repeat=d+1))
    assert direct == other


def faces(A):
    # Only pairs of directions supported by an initial three-point pattern.
    pairs = {}
    for x in A:
        for y in A:
            for z in A:
                if x ^ y ^ z in A:
                    idx = (x ^ y, x ^ z)
                    pairs[idx] = pairs.get(idx, 0) + 1
    full = sum(h*h for h in pairs.values())
    distinct = sum(h*(h-4) for (a, c), h in pairs.items() if a and c and a != c)
    assert distinct % 1344 == 0  # ordered bases and translations
    return len(A), full, distinct


def run():
    check_phase()
    check_weights()
    for d in range(2, 5):
        for mask in range(16):
            count_two_ways(2, d, {x for x in range(4) if mask >> x & 1})
    print("48 direct comparisons for d = 2, 3, 4")
    P = {x for x in range(256) if prime(2*x+1)}
    for n in [0, 600, 630, 770, 840]:
        A = P if not n else {x for x in P if prime(n-2*x-1)}
        print(n, *faces(A))


if __name__ == "__main__":
    run()
