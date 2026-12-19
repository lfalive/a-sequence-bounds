"""Integer cross-checks for the exact list rules. Only the standard library is needed."""


def profile(h, s):
    if not s:
        return 32*h
    if s <= 4*h:
        return 12*h - 2*s
    return max(0, (12*h-s)//2)


def exhaustive(h, allowed):
    """Maximal common-neighbour sizes, for compatibility and incompatibility.

    Translate the first selected vertex to zero. Intersect the relevant
    neighbour masks for the remaining vertices, keeping for each mask
    just the largest number of vertices used. Subsets account for all
    smaller cardinalities in the final downward pass.
    """
    n = 32*h
    full = 2**n - 1
    d = sum(1 << i for i in allowed)
    for compatible in (True, False):
        start = d if compatible else full ^ d
        states = {start: 1}
        for a in range(1, n):
            mask = ((start << a) | (start >> (n-a))) & full
            for ys, s in list(states.items()):
                intersection = ys & mask
                if intersection and s + 1 > states.get(intersection, 0):
                    states[intersection] = s + 1
        largest = [n] + [0]*n
        for ys, s in states.items():
            largest[s] = max(largest[s], ys.bit_count())
        for s in reversed(range(1, n)):
            largest[s] = max(largest[s], largest[s+1])
        if compatible:
            assert max(min(s, b) for s, b in enumerate(largest)) == 8*h+2
        else:
            assert largest == [profile(h, s) for s in range(n+1)]


def check(h):
    n = 32*h
    g = set(range(n))
    allowed = set(range(4*h,14*h+1)) | set(range(18*h,28*h+1))
    free = set(range(4*h+1)) | set(range(16*h,20*h+1))
    assert len(free) == 8*h+2
    assert all((8*h+a-b) % n in allowed for a in free for b in free)
    exhaustive(h, allowed)
    for s in range(1, 12*h-1):
        t = profile(h, s)
        if s <= 4*h:
            extremal = set(range(4*h, 4*h+s))
        else:
            both = list(range(4*h,12*h-t)) + list(range(22*h,26*h-t))
            extremal = set(both[:s])
        assert len(extremal) == s and extremal <= allowed
        assert len(g - {(x+y) % n for x in extremal for y in allowed}) == t

    assert min(s+profile(h, s) for s in range(1,n+1)) == 8*h
    # Sharp list counterexample at 8h-1 available low residues per block.
    prev = g
    counts = []
    while prev:
        reached = {(x+y) % n for x in prev for y in allowed}
        lost = g - reached
        assert len(lost) == profile(h, len(prev))
        s = max(0, 8*h-1-len(lost))
        assert s < len(prev)
        if s <= 4*h:
            template = list(range(4*h,4*h+s))
        else:
            t = profile(h, s)
            template = (list(range(4*h,12*h-t)) + list(range(22*h,26*h-t)))[:s]
        low = {(min(prev)+x) % n for x in template}
        offered = low | set(sorted(lost)[:8*h-1-s])
        assert len(offered) == 8*h-1 and (offered & reached) == low
        counts.append(s)
        prev = low
    return counts


if __name__ == "__main__":
    for h in range(2, 5):
        print('H =', h, 'sharp counterexample prefix counts:', check(h))
