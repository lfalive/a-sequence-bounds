"""Integer and rational certificate for A degree multiplicity bound for 2-domination.

Run with Python 3.10 or newer and assertions enabled. A floating logarithm
only proposes an integer. No comparison of floating values is used.
"""

from fractions import Fraction
from math import log

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

# Fixed point scale, exponential subdivisions and logarithm proposal scale.
D = 10**28
M = 2**40
H = 10**10
T, J, I = 2000, 360, 150
K, B, CUT = 22, 33, 400


def exp_below(x):
    """For integer x return a lower bound on D exp(x/D)."""
    y = D + x // M
    assert y >= 0
    for _ in range(40):
        y = y * y // D
    return y


def log_cost(q):
    """Return an integer upper bound on -D log(q/D)."""
    assert 0 < q <= D
    if (D - q) * 100000 <= D:
        return ((D - q) * D + q - 1) // q
    # The entire acceptance test is the next integer inequality.
    y = (int(-log(q / D) * H) + 3) * (D // H)
    assert y >= 0 and q * exp_below(y) >= D * D
    return y


def check_tail():
    z = Fraction(37, 40)
    first = (CUT + 1) ** 2 * z ** (CUT - 1)
    ratio = z * Fraction(CUT + 2, CUT + 1) ** 2
    assert first < Fraction(1, 2) and ratio < 1
    assert 2 * first / (1 - ratio) < Fraction(1, 10**6)


def grid_point(j):
    """Lower bound on expected score at t=j/T in the form u*n-v*m."""
    assert I <= j <= J
    z = T - j
    cost = D // 10**6
    gains = []
    for d in range(3, CUT):
        den = T**d
        own = den - (z + d * j) * z ** (d - 1)
        regular = den - (z + (d - 1) * j) * z ** (d - 1)
        a = log_cost(D * own // den)
        c = log_cost(D * regular // den)
        cost += a + d * c
        if d > 25:
            continue
        # Conditional chance of two early labels given at least one selected.
        num = T ** (d - 1) - (z + (d - 1) * j) * z ** (d - 2)
        denom = T ** (d - 1) - (T - J) ** (d - 1)
        w = D if j == J else (B - min(K, d)) * D // B
        rate = min(w, D * num // denom)
        assert 0 <= rate <= D and regular > 0
        extra = z * (T - J) ** (d - 1) * rate
        # log(1+x) >= 2x/(2+x), x = extra/(D*regular).
        beta = (2 * D * extra) // (2 * D * regular + extra)
        gains.append((d * c, beta))

    corrected = cost
    for _ in range(3):
        u = corrected // 60
        assert u > 0
        corrected = cost
        for contribution, beta in gains:
            h = beta * D // (u + beta + 15 * D // 100)
            assert 0 <= h < D and h * (h + u + beta) <= beta * D
            corrected -= contribution * h // D
        assert corrected > 0
    factor = Fraction(exp_below(-u), D * D)
    return factor * (D + u), factor * corrected


def certificate():
    assert 2 * B == 3 * K and I * 40 == 3 * T and 0 < I < J < T
    assert D % H == D % 10**6 == 0
    check_tail()
    p = Fraction(J, T)
    r = 1 - p
    w = r**4 / p
    y = r**3 * (3 + r / p)
    clipped = K * y - sum((K - d) * d * p * r**d for d in range(3, K))
    a = p + r / B
    b = w + y - (w + clipped) / B
    for j in range(I, J + 1):
        u, v = grid_point(j)
        weight = r / B if j == J else Fraction(1, T)
        a -= weight * u
        b += weight * v
    upper_a = Fraction(17541144, 10**8)
    upper_b = Fraction(646792824, 10**8)
    assert 0 < a < upper_a and 0 < b < upper_b
    assert 4 * upper_a < 1
    assert 60 * upper_a + upper_b < Fraction(16992615, 10**6)
    assert 1 + 4 * upper_a < Fraction(1701646, 10**6) < 2
    return a, b


if __name__ == "__main__":
    a, b = certificate()
    print("Grid points", J - I + 1)
    print("Degree checks", (J - I + 1) * (CUT - 3))
    print("A =", a)
    print("B =", b)
    print("A < 0.17541144, B < 6.46792824")
