"""Independent integer check for the explicit subset-sum-free sequence.
Only the Python standard library is required. Run without -O.
"""
from decimal import Decimal, getcontext
from hashlib import sha256
from pathlib import Path
if not __debug__:
    raise RuntimeError("Run without -O to keep all checks enabled")
getcontext().prec = 40

def rows(d, b, n, offsets):
    return [i*d+b+u for i in range(1,n+1) for u in offsets]

def check_direct(values):
    # Bit s is 1 exactly when some subset sums to s. Larger sums cannot decrease.
    mask = (1 << (max(values)+1)) - 1
    support = 1
    for a in values:
        assert a > 0 and ((support >> a) & 1) == 0
        support |= (support << a) & mask
    return support

def floors(values, scale):
    return sum(scale//v for v in values)

base = [1,2,4,8]
first = base + rows(24,1,55,[0])
offsets = [24*j for j in range(46)]
compact = first + rows(46515,1081,6,offsets)[:267]
assert compact == sorted(set(compact)) and len(compact) == 326
assert max(compact) == 281035 and sum(compact)+1 == 42887522
check_direct(compact)
for m, d, rate, peak in [(6,46515,2065,10565), (9,52566,1993,16616)]:
    excess = sum(max(1081 + x - rate*i, 0) for i in range(1,m+1) for x in offsets)
    assert rate*(m-1)+excess == peak == sum(1081+x for x in offsets[-(m-1):])
    assert sum(first)+peak == d+1081-1
a, b = (floors(compact[:j],10**14) for j in (325,326))
assert (a,b) == (206599714986096,206600070813661)
assert a+325 < 2066*10**11 < b
# A higher resolution check of both inequalities.
assert floors(compact,10**22) == 20660007081382546965552
assert floors(compact[:-1],10**22)+325 == 20659971498625950812373
print("Compact witness: strict crossing at 326, tail seed", sum(compact)+1)
b = rows(52566,1081,9,offsets)
second = first + b
assert sum(first)==37030 and sum(second)==109519744
tiles = [52566*k+v for k in range(8) for v in offsets]
assert len(tiles)==368 and max(tiles)==369042
support = check_direct(second)
differences = {a-b for a in tiles for b in tiles if a>b}
assert max(differences) <= max(second)
assert all(((support >> d) & 1)==0 for d in differences)
print("Direct subset-sum checks:",len(second),"initial elements and",len(differences),"offset differences passed")
D, B, n = 140150272, 369043, 43
assert max(tiles)<B and B+max(tiles)<D
assert sum(second)+(n-1)*(B+max(tiles))<D+B
print("Last block: checked offset separation and carry bound")
third = rows(D,B,n,tiles)
prefix = second + third
assert prefix == sorted(set(prefix)) and len(prefix)==16297
T = 1+sum(prefix)
print("Prefix length:",len(prefix),"maximum:",max(prefix),"tail starts at:",T)
# The exact tail is 2/T. The finite certificate below does not need it.
scale = 10**14
under = len(tiles)*floors([D*i+B+max(tiles) for i in range(1,n+1)], scale)
assert (floors(first,scale),floors(b,scale),under)==(206365980646812,243505557934,1139959120)
cert = floors(second,scale)+under
assert cert==206610626163866 and cert>206610626160000
print("Lean lower certificate:",cert,"/",scale)
scale = 10**32
a = floors(prefix,scale)+2*scale//T
lo,hi = Decimal(a)/scale,Decimal(a+len(prefix)+1)/scale
print("Independent enclosure with tail:",lo,"<= s <",hi)
print("Lean file SHA256:",sha256((Path(__file__).resolve().parents[1] / "lean" / "ReciprocalBest.lean").read_bytes()).hexdigest())
