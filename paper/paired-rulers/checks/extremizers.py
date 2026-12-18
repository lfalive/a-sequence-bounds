"""Verify the explicit extremizers using integer arithmetic, without external packages."""

from itertools import combinations, combinations_with_replacement, product


def check(ok, what):
    if not ok:
        raise ValueError(what)


def sidon(values):
    sums = [a + b for a, b in combinations_with_replacement(values, 2)]
    return len(sums) == len(set(sums))


def bad(values):
    # No pruning by index. Test all ways the new mark can enter an equality.
    out = set(values)
    for a, b in combinations_with_replacement(values, 2):
        if (a + b) % 2 == 0:
            out.add((a + b) // 2)
        out.update(a + b - c for c in values)
    return out


def instance(offsets):
    d = len(offsets)
    check(len(set(offsets)) == d and all(r and r % 2 == 0 for r in offsets), "offsets")
    R = max(map(abs, offsets), default=0)
    L = 100 * (R + 1)
    K = 10 * L * 10**d
    N = 2 * K
    u = [K + L * 10**j for j in range(1, d + 1)]
    v = [N + r - x for r, x in zip(offsets, u)]
    check(sidon(u) and sidon(v), "old marks")
    left = bad(u)
    right = {N - y for y in bad(v)}
    half = (d**3 + d) // 2
    check(len(left) == len(right) == half, "single-column count")
    links = sum(a + b in offsets for a, b in combinations_with_replacement(offsets, 2))
    opposite = sum(a + b == 0 for a, b in combinations(offsets, 2))
    check(len(left & right) == links + opposite, "joint count")
    forbidden = left | right
    check(all(0 < x < N for x in forbidden), "outside the legal interval")
    if d <= 5:
        for x in forbidden:
            check(not sidon(u + [x]) or not sidon(v + [N - x]), "false positive")
    return len(forbidden)


def main():
    tests = 0
    for d in range(41):
        for sign in (1, -1):
            r = [sign * 2 * j for j in range(1, d + 1)]
            check(instance(r) == d**3 + d - d**2 // 4, "progression")
            tests += 1
        p = d // 2
        r = [2 * j for j in range(-(d - p), p + 1) if j]
        check(instance(r) == d**3 + d - 3 * d**2 // 8, "balanced")
        tests += 1
    for signs in product((1, -1), repeat=8):
        instance([2 * j * s for j, s in enumerate(signs, 1)])
        tests += 1
    for d in range(1, 11):
        for subset in combinations(range(1, 11), d):
            check(instance([2 * j for j in subset]) >= d**3 + d - d**2 // 4, "extremum")
            tests += 1
    print(f"PASS {tests} exact instances including both directions through d=40")


if __name__ == "__main__":
    main()
