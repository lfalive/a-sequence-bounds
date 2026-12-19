"""Independent finite checks. No floating-point comparisons or external packages."""
from itertools import combinations_with_replacement, combinations, product
from math import gcd, prod


def test_rounding(q, slopes, offsets, weights):
    # Coordinates have denominator D. Integer lifts may be negative.
    D, m = 97, q*q
    def label(x):
        z = 0
        for a, b, c in zip(slopes, offsets, weights):
            y = m * (a*x + b)
            v = (2*y+D)//(2*D)
            if 4*abs(y-D*v) >= D:
                return None
            z += c*v
        return z % m

    def possibles(delta):
        digits = []
        for a in slopes:
            v = m*a*delta
            near = {i for i in range(v//D-1, v//D+3) if abs(i*D-v) < D}
            assert 1 <= len(near) <= 2
            digits.append(near)
        return {sum(c*x for c,x in zip(weights,w)) % m for w in product(*digits)}

    pool = {x: label(x) for x in range(-38,39) if label(x) is not None}
    pairs = [(x+y, pool[x]+pool[y]) for x,y in combinations_with_replacement(pool,2)]
    allowed = {d: possibles(d) for d in range(-152,153)}
    assert allowed[0] == {0}
    for (s,u), (t,v) in product(pairs, repeat=2):
        assert (u-v) % m in allowed[s-t]
    return allowed, len(pairs)**2


def test_codes():
    k, primes, d = 4, (5,7,11), 2
    data = [test_rounding(q, (17,31), (7,37), (1,2)) for q in primes]
    counts = 0
    for start in range(9*k):
        rows = list(range(start,start+k))
        common = [j for j in range(3)
                  if len({(i//k-j)//3 for i in rows}) == 1]
        assert len(common) >= 2
        J = common[:2]
        Q = prod(primes[j] for j in J)
        for b in range(1,2*k+1):
            for t in (-2,0,3):
                n = 1
                for j in J:
                    p = primes[j]
                    vals = {z%p for z in data[j][0][-t*b]}
                    n *= sum((x*b)%p in vals for x in range(p))
                assert n <= 2**(d*len(J))*gcd(b,Q)
                counts += 1
        assert sum(gcd(b,Q) for b in range(1,2*k+1)) <= 2*k*2**len(J)
    # Recover pairs even when the interval crosses zero or a multiple of p.
    p = 11
    recovery = 0
    for start in range(-2*p,2*p):
        for n in range(2,p+1):
            seen = set()
            for i,j in combinations_with_replacement(range(start,start+n),2):
                key = i+j, (i*i+j*j)%p
                assert key not in seen
                seen.add(key)
                recovery += 1
    print("Rounding comparisons",sum(c for _,c in data))
    print("Scalar bounds",counts)
    print("Pair recoveries",recovery)


def sidon(xs):
    s = {i+j for i,j in combinations_with_replacement(xs,2)}
    return len(s) == len(xs)*(len(xs)+1)//2


def test_switches():
    # Each transition replaces just one prime-square component.
    primes = (3,5,7)
    mods = [q*q for q in primes]
    m = prod(mods)
    split = [m//v * pow(m//v, -1, v) % m for v in mods]

    def lift(values):
        return sum(e*a for e,a in zip(split,values)) % m

    trials = 0
    for index, q in enumerate(primes):
        for u, z in product(range(-13,14),range(5)):
            for l0, l1 in product(range(q),repeat=2):
                target = [z*prime + u for prime in primes]
                target[index] = z*q + l0*u
                target2 = list(target)
                target2[index] = z*q + l1*u
                # Check the reduction to one shared target after revealing
                # the changing coordinate, including intermediate states.
                for unit in (1,2,11):
                    old = mods[index] * (u-z)
                    new = mods[index]*z + pow(unit,-1,mods[index])*(l1-l0)*u
                    v0 = [unit*new if j<index else old for j in range(3)]
                    v1 = [unit*new if j<=index else old for j in range(3)]
                    assert (lift(target)-lift(v0)) % m == (lift(target2)-lift(v1)) % m
                    trials += 1
    print("One-component transitions",trials)


def test_repair():
    tests = 0
    for old in combinations(range(-6,7),4):
        if not sidon(old):
            continue
        for mask in range(16):
            other = {a for i,a in enumerate(old) if (mask >> i) & 1}
            primary = set(old) - other
            # Single new entry and three primary entries.
            alone = {b+c-a for a,b,c in product(primary, repeat=3)}
            mid = {(a+b)//2 for a,b in product(old,repeat=2)}
            first = {b+c-a for a,b,c in product(other,old,old)}
            second = {a+b-c for a,b,c in product(other,old,old)}
            banned = mid | first | second
            assert len(banned) <= (1+2*len(other))*len(old)**2
            for x in range(-20,21):
                if x not in alone and x not in banned:
                    assert sidon(old+(x,))
                    tests += 1
    print("Valid insertions",tests)


if __name__ == "__main__":
    test_codes()
    test_repair()
    test_switches()
