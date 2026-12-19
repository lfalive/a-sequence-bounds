"""Exact primal/dual checks for k-wise sampling of a matching.

The only data supplied are orbit bases (p,m), counting ++ and -- edges.
The program reconstructs the extremal law and the dual polynomial,
then checks every constraint. No solver or third-party library is needed.
"""

from fractions import Fraction as Q
from itertools import product
from math import comb


BASES = {
    (4, 8): [(0, 1), (0, 2), (0, 8), (2, 3), (2, 6), (3, 0), (3, 1), (3, 2), (8, 0)],
    (4, 16): [(0, 3), (0, 4), (4, 4), (4, 5), (4, 10), (4, 11), (6, 2), (7, 1), (8, 1)],
    (4, 32): [(0, 6), (0, 7), (7, 10), (7, 11), (8, 8), (8, 21), (9, 6), (11, 5), (13, 4)],
    (8, 8): [
        (0, 1), (0, 2), (0, 4), (0, 5), (0, 8), (1, 1), (1, 3), (1, 4), (1, 7),
        (2, 0), (2, 1), (2, 2), (2, 3), (2, 6), (3, 2), (3, 3), (3, 4), (3, 5),
        (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (7, 1), (8, 0),
    ],
    (8, 16): [
        (0, 3), (0, 4), (0, 8), (0, 9), (1, 10), (2, 6), (2, 7), (3, 2), (3, 3),
        (3, 4), (3, 5), (4, 2), (5, 1), (5, 5), (5, 6), (5, 10), (6, 2), (6, 3),
        (6, 4), (6, 10), (7, 3), (8, 1), (9, 0), (9, 1), (12, 4),
    ],
    (8, 32): [
        (0, 6), (0, 7), (0, 17), (0, 18), (4, 14), (5, 11), (5, 12), (6, 8),
        (7, 5), (7, 6), (9, 4), (9, 10), (9, 14), (10, 4), (10, 8), (10, 9),
        (10, 17), (11, 7), (12, 4), (12, 7), (13, 3), (13, 6), (14, 3), (22, 8), (23, 9),
    ],
}

BIASED_BASES = {
    (8, 1): [(0, 4), (0, 6), (0, 8), (1, 2), (1, 5), (1, 7), (2, 0), (2, 2), (2, 4)],
    (8, 3): [(0, 0), (3, 1), (3, 4), (4, 0), (4, 1), (4, 4), (6, 0), (7, 0), (7, 1)],
    (16, 1): [(0, 8), (0, 9), (0, 11), (1, 11), (1, 15), (2, 0), (2, 6), (2, 9), (2, 14)],
    (16, 3): [(0, 0), (7, 2), (7, 3), (8, 1), (8, 2), (8, 4), (10, 0), (12, 1), (13, 1)],
    (32, 1): [(0, 18), (0, 19), (2, 21), (3, 15), (3, 17), (3, 23), (3, 25), (3, 27), (4, 0)],
    (32, 3): [(0, 0), (16, 1), (16, 2), (16, 3), (16, 4), (20, 1), (20, 12), (21, 1), (23, 2)],
}


def require(condition):
    if not condition:
        raise ArithmeticError("certificate check failed")


def solve(rows, rhs):
    """Gauss-Jordan elimination on a square invertible matrix."""
    n = len(rhs)
    require(len(rows) == n and all(len(a) == n for a in rows))
    A = [[Q(x) for x in a] + [Q(y)] for a, y in zip(rows, rhs)]
    for j in range(n):
        i = next(i for i in range(j, n) if A[i][j])
        A[i], A[j] = A[j], A[i]
        pivot = A[j][j]
        A[j] = [x / pivot for x in A[j]]
        for i in range(n):
            if i != j and A[i][j]:
                scale = A[i][j]
                A[i] = [x - scale * y for x, y in zip(A[i], A[j])]
    return [a[-1] for a in A]


def dot(u, v):
    return sum(x * y for x, y in zip(u, v))


def verify_basis(k, r, basis, q=Q(1, 2), verbose=True):
    # An orbit of endpoint monomials touches j edges once and h twice.
    # The sign (-1)^h is included so that the marker is -uv on each whole edge.
    indices = [(j, h) for j in range(k + 1)
               for h in range((k - j) // 2 + 1) if j + h <= r]

    def column(p, m):
        coeff = {(0, 0): 1}
        for x, a in [(2, -1)] * p + [(-2, -1)] * m + [(0, 1)] * (r - p - m):
            coeff = {(j, h): coeff.get((j, h), 0) + x * coeff.get((j-1, h), 0)
                     + a * coeff.get((j, h-1), 0) for j, h in indices}
        return [coeff[t] for t in indices]

    orbits = {(p, m): column(p, m) for p in range(r+1) for m in range(r+1-p)}
    B = [orbits[key] for key in basis]
    transpose = list(zip(*B))
    # Under independent signs the expected generating function equals
    # (1 + 2*z*(2*q-1) - w*(2*q-1)^2)^r.
    target = [comb(r, j) * comb(r-j, h) * 2**j * (-1)**h * (2*q-1)**(j+2*h)
              for j, h in indices]
    law = solve(transpose, target)
    require(min(law) >= 0 and sum(law) == 1)
    require([dot(row, law) for row in transpose] == target)
    reward = [int(p == 0) for p, m in basis]
    price = solve(B, reward)
    for (p, m), col in orbits.items():
        require(dot(price, col) >= int(p == 0))
    optimum = dot(law, reward)
    require(optimum == dot(price, target))
    require((1-q*q)**r <= optimum <= 1)
    if k >= 2*r:
        require(optimum == (1-q*q)**r)
    if verbose:
        print(f"M_{k},q={q}({r}) = {optimum}   ({float(optimum):.10f})")


def cost(r, b):
    return (2*r*(r-1) - 16*r*(r-1)*b + (32*r**3 + 128*r*r - 144*r)*b**2
            + (-960*r**3 + 2016*r*r - 1088*r)*b**3
            + (960*r**4 - 2496*r**3 + 2096*r*r - 544*r)*b**4)


def verify_score():
    for r in range(9):
        # Enumerate endpoint strings independently of the orbit calculation.
        hist = {}
        for z in product((-1, 1), repeat=2*r):
            x = sum(z)
            a = -sum(z[i]*z[i+1] for i in range(0, len(z), 2))
            require((a == r+x) == all(z[i]+z[i+1] != 2 for i in range(0, len(z), 2)))
            hist[x, a] = hist.get((x, a), 0) + 1
        for b in map(Q, [-2, -1, 0, 1, 2]):
            avg = sum(n * ((a + b*(x*x - 2*r))**2 - r)**2 for (x, a), n in hist.items())
            require(avg == 4**r * cost(r, b))
    for r, d in [(512, 192), (1000, 320), (4096, 768)]:
        b = Q(1, d)
        level = r - 2*b*r - 1/(4*b)
        require(level > 0 and level**2 > r)
        bound = cost(r, b) / (level**2 - r)**2
        require(bound * r**2 < 4)
        if r == 1000:
            require(bound < Q(335, 10**8))
        print(f"r = {r}, b = {b}, r^2 times upper bound = {float(r*r*bound):.8f}")


def verify_coefficients():
    # For s = 8+u the three expressions have degrees at most 3, 6 and 12.
    # Reconstruct every monomial coefficient by exact rational interpolation.
    matrix = [[u**i for i in range(13)] for u in range(13)]
    values = []
    for s in range(8, 21):
        level = s**3 - Q(3, 4)*s**2 - Q(2, 3)*s
        gap = level**2 - s**3
        values.append((level, gap, 4*gap**2 - s**6*cost(s**3, Q(1, 3*s*s))))
    for rhs in zip(*values):
        coeffs = solve(matrix, rhs)
        require(coeffs[0] > 0 and min(coeffs) >= 0)


if __name__ == "__main__":
    for (k, r), basis in BASES.items():
        verify_basis(k, r, basis)
    for (r, numerator), basis in BIASED_BASES.items():
        verify_basis(4, r, basis, Q(numerator, 4))
    # If k covers all 2r endpoints, use every orbit and check the forced answer.
    for r in range(5):
        basis = [(p, m) for p in range(r+1) for m in range(r+1-p)]
        for j in range(5):
            verify_basis(8, r, basis, Q(j, 4), verbose=False)
    verify_score()
    verify_coefficients()
    print("All exact certificates, boundary cases and polynomial checks passed.")
