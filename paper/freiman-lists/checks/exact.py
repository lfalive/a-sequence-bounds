"""Exact finite checks for Freiman homomorphisms with prescribed lists.

Only the Python standard library is used. The finite circle calculation
tests Fourier expansion and averaging on a grid. Its orthogonality
conditions are modulo the grid size. The rational rank estimate in the
paper uses continuous circles and integer equations.
"""

from collections import Counter, defaultdict, deque
from itertools import combinations, combinations_with_replacement, permutations, product
from math import factorial, gcd, prod

M = 8
# Monic cyclotomic polynomials, in sparse form with increasing degrees.
PHI = {24: {0: 1, 4: -1, 8: 1}, 32: {0: 1, 16: 1},
       48: {0: 1, 8: -1, 16: 1},
       56: {4 * i: (-1)**i for i in range(7)}}


def units(k):
    return [c for c in range(1, k) if gcd(c, k) == 1]


def value(a, b, c, x, k):
    z, r = divmod((a * x + b) % (k * M) + M // 2, M)
    r -= M // 2
    w = max(0, 4 - 2 * abs(r))
    return w, (c * z) % k if w else 0


def direct(k, xs, t):
    """Sum Q_b^t over two affine coordinates and both unit multipliers."""
    q = M * k
    states = Counter()
    for a, b, c in product(range(q), range(q), units(k)):
        row = tuple(value(a, b, c, x, k) for x in xs)
        if any(w for w, _ in row):
            states[row] += 1

    sums = [0] * k
    for (r1, n1), (r2, n2) in product(states.items(), repeat=2):
        mass = [0] * k
        for (w1, y1), (w2, y2) in zip(r1, r2):
            mass[(y1 + y2) % k] += w1 * w2
        total = sum(mass)
        for b in range(k):
            sums[b] += n1 * n2 * (k * mass[b] - total) ** t
    assert len(set(sums)) == 1
    return sums[0]


def cyclic_product(f, g):
    q = len(f)
    out = [0] * q
    for i, x in enumerate(f):
        if x:
            for j, y in enumerate(g):
                if y:
                    out[(i + j) % q] += x * y
    return out


def product_weight(vs, q):
    # M times the Fourier coefficient at v is 4 + 2*zeta^v + 2*zeta^(-v).
    # Store a polynomial in zeta modulo zeta^q=1.
    out = [1] + [0] * (q - 1)
    for v in vs:
        out = [4 * out[i] + 2 * (out[i - v] + out[(i + v) % q])
               for i in range(q)]
    return out


def constant(f):
    # Evaluate at a primitive q-th root by division by Phi_q.
    poly = PHI[len(f)]
    d = max(poly)
    f = f[:]
    for i in range(len(f) - 1, d - 1, -1):
        a = f[i]
        for j, b in poly.items():
            f[i - d + j] -= a * b
    assert not any(f[1:])
    return f[0]


def fourier(k, xs, t):
    """Sum the same moments, imposing both row orthogonality conditions."""
    q = M * k
    nonzero = [i for i in range(q) if i % k]
    # Tuples with repeated entries are needed. Only simultaneous
    # permutations of the summands are identified.
    tuples = list(combinations_with_replacement(xs, t))
    rows = {x: defaultdict(lambda: [0] * q) for x in tuples}
    inverse = [pow(c, -1, k) for c in units(k)]
    for start in product(nonzero, repeat=t - 1):
        last = -sum(start) % q
        if last % k == 0:
            continue
        v = start + (last,)
        compatible = [x for x in tuples if sum(a * b for a, b in zip(v, x)) % q == 0]
        if not compatible:
            continue
        f = product_weight(v, q)
        for ci in inverse:
            u = tuple(ci * a % k for a in v)
            assert sum(u) % k == 0  # hence the phase for b is 1
            for x in compatible:
                g = rows[x][u]
                for i, a in enumerate(f):
                    g[i] += a

    total = [0] * q
    for x in tuples:
        count = factorial(t) // prod(factorial(n) for n in Counter(x).values())
        for g in rows[x].values():
            for i, a in enumerate(cyclic_product(g, g)):
                total[i] += count * a
    n = q**4 * constant(total)
    den = M ** (2 * t)
    assert n % den == 0
    return n // den


def check_lifts(k, steps):
    """Test the diameter and the telescoping identity on a signed walk."""
    graph = set(steps) | {-c for c in steps}
    # A noncanonical three-coordinate lift of c * (1,2,3) mod k.
    vec = {c: (c, 2 * c - k, 3 * c + k) for c in steps}
    w = {0: (0, 0, 0)}
    dist = {0: 0}
    queue = deque([0])
    while queue:
        a = queue.popleft()
        for c in graph:
            b = (a + c) % k
            if b in w:
                continue
            sign = 1 if c > 0 else -1
            w[b] = tuple(x + sign * y for x, y in zip(w[a], vec[abs(c)]))
            dist[b] = dist[a] + 1
            queue.append(b)
    assert len(w) == k and len(steps) * max(dist.values()) <= 3 * k
    for j in range(3):
        defects = [w[a][j] + w[1][j] - w[(a + 1) % k][j] for a in range(k)]
        assert all(z % k == 0 for z in defects)
        assert sum(z // k for z in defects) == w[1][j]


def check_colours():
    """Test the one-coordinate Fourier identity and independent swaps."""
    k = 7
    labels = {0: 2, 1: 4, 3: 5}
    q = M * k
    # J={0,1,3} is Sidon in C_7. Multiply both sides of the
    # discrete identity by 8*|J| to clear the normalizations.
    for u, j in product(range(k), range(q)):
        z, r = divmod(j + M // 2, M)
        r -= M // 2
        z %= k
        f = [0] * q
        if z in labels:
            f[M * u * labels[z] % q] -= q * max(0, 4 - 2 * abs(r))
        for v in range(q):
            for a, shift in labels.items():
                base = v * (j - M * a) + M * u * shift
                for step, weight in [(-v, 2), (0, 4), (v, 2)]:
                    f[(base + step) % q] += weight
        assert constant(f) == 0

    tuples = list(product(labels, repeat=2))
    swaps = 0
    for a, b, c, d in product(tuples, repeat=4):
        if any((x + y - v - w) % k for x, y, v, w in zip(a, b, c, d)):
            continue
        shift = lambda z: sum(labels[x] for x in z)
        assert (shift(a) + shift(b) - shift(c) - shift(d)) % k == 0
        if c != a and c != b:
            swaps += 1
    assert swaps > 0
    print(f"Colour Fourier checks={k*q}, mixed coordinate swaps={swaps}")


def check_potentials():
    """Compare the small-potential criterion with direct matching."""
    rows = list(product(range(3), repeat=3))
    good = 0
    for counts in product(rows, repeat=3):
        total = sum(sum(n*n for n in row) for row in counts)
        # Try several integer targets, scaled to keep these tests exact.
        if not any(sum((m - sum(row))**2 for row in counts) + total < m*m
                   for m in range(1, 10)):
            continue
        assert any(all(counts[i][b] for i, b in enumerate(assignment))
                   for assignment in permutations(range(3)))
        good += 1
    assert good > 0
    print(f"Certified systems of three rows={good}")


def main():
    for k in (3, 4, 6):
        xs = (-7, 0, 2, 5)
        for t in (2, 4):
            a = direct(k, xs, t)
            b = fourier(k, xs, t)
            assert a == b and a > 0
            print(f"k={k} t={t} total={a} (direct and Fourier)")
    check_colours()
    check_potentials()
    checked = 0
    for k in range(2, 13):
        group = units(k)
        for size in range(1, len(group) + 1):
            for steps in combinations(group, size):
                check_lifts(k, steps)
                checked += 1
    print(f"Signed lifts checked for {checked} nonempty unit subsets")


if __name__ == "__main__":
    main()
