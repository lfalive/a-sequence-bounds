"""Exact checks of the finite template and overlapping-interval criteria."""

from cmath import exp
from fractions import Fraction
from itertools import combinations, product
from math import isqrt, pi, sqrt


def sufficient(k, rows, modulus):
    assert k >= 1 and rows >= 1 and modulus >= 1
    z = k * rows
    lo, hi = 0, z
    # Find the smallest T with k*T**rows >= z**rows.
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if k * mid**rows < z**rows:
            lo = mid
        else:
            hi = mid
    assert k * (hi - 1)**rows < z**rows <= k * hi**rows
    return hi, (z - hi) * (2 * modulus * k - 1) // hi + 1


def four_row_parameters(k):
    """Largest integer thresholds in the three row-selection inequalities."""
    assert k > 0
    u = isqrt(4 * k - 1)
    t = isqrt(8 * k * (u + 1) - 1)
    v = (3 * t + 2) // 2
    h = (3 * v + 2) // 2

    def square_size(total):
        return 2 * (2 * total // 3) // 3

    assert u**2 // 4 < k <= (u + 1)**2 // 4
    assert t**2 < 8 * k * (u + 1) <= (t + 1)**2
    assert square_size(h) <= t < square_size(h + 1)
    return u, t, h


def vacancy_bound(n, k, widths=(100, 118, 132, 143, 152)):
    """Apply the overlap recursion from the largest width down to 1/(18k)."""
    unit = Fraction(1, 18 * k * widths[0])

    def H(w, d):
        return 6 - 4 * n * w + n * (n - 1) * (w**2 + 2 * d**2)

    p = H(widths[-1] * unit, 0) / 6
    for i in range(len(widths) - 2, -1, -1):
        w = widths[i] * unit
        d = (widths[i + 1] - widths[i]) * unit
        assert 0 <= 2 * d <= w and w + 2 * d <= 1
        p = (H(w, d) + 4 * p) / 10
    return p


def check_four():
    k = 31
    u, t, h = four_row_parameters(k)
    assert (u, t, h) == (11, 54, 124)
    bound = 9 * k * vacancy_bound(619, k)
    assert bound == Fraction(54_482_783_851, 435_937_500)
    assert bound < h + 1
    # This particular recursion does not certify 618.
    assert h + 1 <= 9 * k * vacancy_bound(618, k)
    # The row coordinate recovers the two binary digit sums.
    for a, b in product(range(9), repeat=2):
        if a % 3 != b % 3:
            outcomes = {(2 * a + (b - a) * x + 3 * y) % 9
                        for x, y in product(range(3), repeat=2)}
            assert len(outcomes) == 9
    for a, i in product(range(9), range(31)):
        j = (217 * a + 63 * i) % 279
        assert j % 9 == a and j % 31 == i
    # A multiple of three uses the row offsets in the appendix.
    k = 27
    assert four_row_parameters(k) == (10, 48, 110)
    assert 9 * k * vacancy_bound(523, k) < 111
    print(f"F(31) <= 619, expected empty cells <= {bound} < 125")


def solve_support(matrix, indices):
    """Solve A x = 1 on a potential support using rational row operations."""
    size = len(indices)
    rows = [[Fraction(matrix[i][j]) for j in indices] + [Fraction(1)]
            for i in indices]
    for j in range(size):
        pivot = next((i for i in range(j, size) if rows[i][j]), None)
        if pivot is None:
            return None
        rows[j], rows[pivot] = rows[pivot], rows[j]
        rows[j] = [x / rows[j][j] for x in rows[j]]
        for i in range(size):
            if i != j:
                rows[i] = [x - rows[i][j] * y for x, y in zip(rows[i], rows[j])]
    return [r[-1] for r in rows]


def balance(W):
    """Find a probability vector satisfying the first order conditions."""
    shifts = [{a + b for b in W} for a in W]
    matrix = [[len(A & B) for B in shifts] for A in shifts]
    for size in range(len(W), 0, -1):
        for indices in combinations(range(len(W)), size):
            x = solve_support(matrix, indices)
            if x is None or min(x) < 0 or not sum(x):
                continue
            mu = [Fraction(0)] * len(W)
            for i, v in zip(indices, x):
                mu[i] = v / sum(x)
            energy = 1 / sum(x)
            if all(sum(a * b for a, b in zip(row, mu)) >= energy for row in matrix):
                return mu, energy
    raise AssertionError("No balancing vector found")


def check_encoding():
    """Exact graph and energy identities, followed by numerical Fourier checks."""
    N, k = 7, 4
    M, Q = 2 * N, 2 * N * k
    chars = [{(x, y): exp(-2j * pi * (a * x / M + b * y / k))
              for x, y in product(range(1, N + 1), range(k))}
             for a, b in product(range(M), range(k))]
    count = 0
    for W in combinations(range(1, N + 1), k):
        mu, energy = balance(W)
        assert sum(mu) == 1 and min(mu) >= 0 and energy >= Fraction(k**2, M)
        support_size = len({x + y for x, y in product(W, repeat=2)})
        for labels in product(range(k), repeat=k):
            D = list(zip(W, labels))
            sums = {(x + y, (c + d) % k) for (x, c), (y, d) in product(D, repeat=2)}
            if len(sums) != support_size:
                continue
            count += 1
            r = {}
            for (x, c), weight in zip(D, mu):
                for y, d in D:
                    t = ((x + y) % M, (c + d) % k)
                    r[t] = r.get(t, 0) + weight
            assert sum(r.values()) == k and sum(v * v for v in r.values()) == energy
            for x, c in D:
                for j in range(k):
                    score = sum(r.get(((x + y) % M, (j + d) % k), 0) for y, d in D)
                    if j == c:
                        assert score >= energy
                    else:
                        assert score == 0

            # Absolute Fourier coefficients with the normalizations of Section 5.
            fhat = [abs(sum(ch[z] for z in D)) / Q for ch in chars]
            mhat = [abs(sum(ch[z] * float(w) for z, w in zip(D, mu))) / Q
                    for ch in chars]
            assert abs(sum(a * a for a in fhat) - k / Q) < 1e-12
            assert abs(sum((a * b)**2 for a, b in zip(fhat, mhat))
                       - float(energy) / Q**3) < 1e-12
            norm = Q**2 / (k * sqrt(float(energy / k)))
            assert norm * sum(a * a * b for a, b in zip(fhat, mhat)) <= 1 + 1e-10
    print(f"Verified {count} consistent labellings with N={N} and k={k}")


if __name__ == "__main__":
    for k in [25, 31, 100, 1_000, 10_000, 1_000_000]:
        n, d, t = min((n, d, t) for d in range(7)
                      for t, n in [sufficient(k, 2**d, 3**d)])
        print(k, d, 2**d, 3**d, t, n)
    assert sufficient(31, 4, 9) == (53, 747)
    check_four()
    check_encoding()
