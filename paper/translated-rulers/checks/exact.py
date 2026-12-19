"""Independent modular checks. Only the Python standard library is needed."""
from itertools import product, combinations_with_replacement
from math import isqrt


def check(h):
    p = next(n for n in range(h + 1, 2*h + 1)
             if all(n % d for d in range(2, isqrt(n) + 1)))
    m = 256*h*h
    shifts = [2*u + 64*h*v for u in range(2*h) for v in range(4*h)]
    assert len(set(t % m for t in shifts)) == 8*h*h
    assert all(t % 2 == 0 for t in shifts)
    # The quadratic term and block bit repeat after 2hp positions.
    # A common translation of a pair of blocks cancels from every comparison.
    diff = {(a-b) % m for a,b in product(shifts, repeat=2)}
    count = 0
    allowed = [s for s in range(0,64*h,2) if 8*h<=s<=28*h or 36*h<=s<=56*h]
    assert len(allowed) == 20*h + 2
    assert all(8*h <= a*t % (64*h) <= 56*h for t in allowed for a in [-2,-1,1,2])
    adaptive = {s + 64*h*v for s in allowed for v in range(4*h)}
    count2 = 0
    for i in range(2*h*p):
        rows = range(i, i+h)
        for d in (0,1,2,3,5,6,7,8):
            col = [1 + (4-d)*j + 16*h*((j//h)%2) + 64*h*(j*j % p)
                   for j in rows]
            for delta in diff:
                x = [a + delta*(j//h - i//h) for j, a in zip(rows, col)]
                sums = {(a+b) % m for a,b in combinations_with_replacement(x,2)}
                assert len(sums) == h*(h+1)//2, (h, i, delta, d)
                count += 1
            no_bit = [a - 16*h*((j//h)%2) for j,a in zip(rows,col)]
            for delta in adaptive:
                x = [a + delta*(j//h - i//h) for j, a in zip(rows, no_bit)]
                sums = {(a+b) % m for a,b in combinations_with_replacement(x,2)}
                assert len(sums) == h*(h+1)//2, (h, i, delta, d)
                count2 += 1
    return count, count2


if __name__ == "__main__":
    print("windows including slope and relative shift", list(map(sum, zip(*(check(h) for h in range(2, 7))))))
