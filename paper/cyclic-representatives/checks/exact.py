"""Exact integer evaluation of the finite template criterion."""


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


if __name__ == "__main__":
    for k in [25, 31, 100, 1_000, 10_000, 1_000_000]:
        n, d, t = min((n, d, t) for d in range(7)
                      for t, n in [sufficient(k, 2**d, 3**d)])
        print(k, d, 2**d, 3**d, t, n)
    assert sufficient(31, 4, 9) == (53, 747)
