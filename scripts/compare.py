"""Reproduce the numerical comparison in the note with exact rational arithmetic.

Use Python 3.10+. No network, third-party packages or copies of publications.
The two formulae for Yang's rows are transcribed from pp. 753-754.
"""
from fractions import Fraction
from itertools import accumulate

if not __debug__:
    raise RuntimeError("Run without -O to keep the checks enabled")


def check_admissible(seq):
    # Bit y records reachability using only previous terms. Larger sums cannot
    # return below max(seq) because every term is strictly positive.
    assert seq and min(seq) > 0 and seq == sorted(set(seq))
    mask = (1 << (seq[-1] + 1)) - 1
    bits = 1
    for x in seq:
        assert (bits >> x) & 1 == 0, x
        bits |= (bits << x) & mask


def reciprocal(seq):
    return sum((Fraction(1, x) for x in seq), Fraction())


def enclosure(x, places=24):
    # Both inequalities are strict for the rationals used below.
    scale = 10**places
    a, r = divmod(x.numerator * scale, x.denominator)
    assert r > 0

    def fmt(n):
        q, rem = divmod(n, scale)
        return f"{q}.{rem:0{places}}"

    return f"({fmt(a)}, {fmt(a + 1)})"


shared = [1, 2, 4, 8] + [24*i + 1 for i in range(1, 56)]
# Reducing the second spacing by one makes the first term of row nine
# a sum of all old terms and the eight largest entries in row one.
smaller = 52565
largest_eight = [smaller + 1081 + 24*j for j in range(38, 46)]
assert sum(shared) + sum(largest_eight) == 9*smaller + 1081 == 474166

yang = (shared + [38257 + 24*j for j in range(1, 47)]
        + [75504 + 24*k for k in range(1, 46)])
extended = yang + [5304261 + 24*r for r in range(1, 47)]
assert len(yang) == 150 and len(extended) == 196
assert sum(yang) == 5245316 and sum(extended) == 249267266
check_admissible(extended)
y = reciprocal(yang)
e = reciprocal(extended)
assert Fraction("2.0654364912159584") < y < Fraction("2.0654364912159585")
assert Fraction("2.0654451625670710") < e < Fraction("2.0654451625670711")
print("Yang (6), 150 terms:", enclosure(y))
print("Yang concluding remark, 196 terms:", enclosure(e))
# Largest tail of distinct powers of two, all strictly above the prefix sum.
# This is one way of completing a prefix. Other extensions are unrestricted.
for seq, value in ((yang, y), (extended, e)):
    exponent = sum(seq).bit_length()
    assert 2**(exponent - 1) <= sum(seq) < 2**exponent
    total = value + Fraction(2, 2**exponent)
    assert total < Fraction("2.066")
    print(f"{len(seq)} terms plus all powers from 2^{exponent}:", enclosure(total))

second = shared + [52566*i + 1081 + 24*j
                   for i in range(1, 10) for j in range(46)]
check_admissible(second)
threshold = Fraction(1033, 500)
cross = next(i for i, subtotal in enumerate(
    accumulate(Fraction(1, x) for x in second), 1) if subtotal > threshold)
prefix = second[:cross]
assert len(prefix) == 428 and prefix[-1] == 474175
assert sum(prefix) == 88157029
assert sum(10**14 // x for x in prefix) == 206600007068466
assert reciprocal(prefix[:-1]) < threshold < reciprocal(prefix)
print("Our 427-term prefix:", enclosure(reciprocal(prefix[:-1])))
print("Our 428-term prefix:", enclosure(reciprocal(prefix)))
print("Our 473-term prefix:", enclosure(reciprocal(second)))

# Enclose the full series by integer division at scale 10^32. Its admissibility
# is proved in Lean and cross-checked separately by verify.py.
full = second + [140150272*i + 369043 + 52566*k + 24*j
                 for i in range(1, 44) for k in range(8) for j in range(46)]
assert len(full) == 16297 and sum(full) + 1 == 48799103007297
scale = 10**32
low = sum(scale//x for x in full) + 2*scale//(sum(full) + 1)
lo = Fraction(low, scale)
hi = Fraction(low + len(full) + 1, scale)
gap0, gap1 = lo - e, hi - e
assert Fraction("0.00066110473467585690") < gap0 < gap1 < Fraction("0.00066110473467585691")
assert lo > Fraction("2.0661062616")
print("Full sum minus Yang's 196-term sum lies strictly between")
print("0.00066110473467585690 and 0.00066110473467585691")
