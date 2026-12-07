"""Exact finite checks for complete/active affine-block bounds.

No floating-point arithmetic, no root search, and no claims of Lean checking.
"""
from collections import Counter
from itertools import combinations_with_replacement
from random import Random

rng = Random(4120261207)
checks = Counter()


def ceil_cuberoot_ratio(a, b):
    assert a >= 0 and b > 0
    lo, hi = 0, 1
    while b * hi**3 < a:
        hi *= 2
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if b * mid**3 >= a:
            hi = mid
        else:
            lo = mid
    return 0 if a == 0 else hi


def assert_b3(sites):
    assert len(sites) == len(set(sites))
    sums = [sum(t) for t in combinations_with_replacement(sites, 3)]
    assert len(sums) == len(set(sums))
    checks['genuine triple sums'] += len(sums)


def audit(original_sizes, blocks, magnitudes, cuts, thresholds):
    assert len(original_sizes) == len(blocks) == len(magnitudes)
    for j, (n, b, m) in enumerate(zip(original_sizes, blocks, magnitudes)):
        assert n >= sum(original_sizes[:j])
        assert 2 <= len(b) <= n <= 2 * len(b)
        assert min(b) > 0
        assert len(b) == len(set(b))
        assert (max(b)-min(b)) * 18 >= m * len(b)**3
    flat = [x for b in blocks for x in b]
    assert len(flat) == len(set(flat))
    for x in cuts:
        if x <= 0:
            continue
        counts = [sum(y <= x for y in b) for b in blocks]
        active = [j for j,b in enumerate(blocks) if min(b) <= x < max(b)]
        completed = [j for j,b in enumerate(blocks) if max(b) <= x]
        assert sum(counts) == sum(y <= x for y in flat)
        assert set(active).isdisjoint(completed)
        for j,k in enumerate(counts):
            if k >= 2:
                assert magnitudes[j]*k**3 <= 18*x
            assert k <= 1 + ceil_cuberoot_ratio(18*x,magnitudes[j])
            if k == 1 and magnitudes[j] > x:
                checks['extreme singleton checks'] += 1
            checks['individual cut bounds'] += 1
        checks['cuts'] += 1
        checks['overlapping cuts'] += len(active) > 1
        for M in thresholds:
            ac = [j for j in active if magnitudes[j] > M]
            co = [j for j in completed if magnitudes[j] > M]
            ca = sum(counts[j] for j in ac)
            cc = sum(counts[j] for j in co)
            if co:
                j = max(co)
                assert cc <= 4*len(blocks[j])
                assert M*cc**3 <= 4**3*18*x
                checks['nonempty complete bounds'] += 1
            active_ceiling = len(ac) + sum(ceil_cuberoot_ratio(18*x,magnitudes[j]) for j in ac)
            assert ca <= active_ceiling
            assert ca + cc <= 4*ceil_cuberoot_ratio(18*x,M) + active_ceiling
            checks['threshold cut bounds'] += 1
    checks['block systems'] += 1


# True B3 image unions, with image order arbitrarily permuted and intervals
# heavily interleaved. Original and image sets are all powers of base 4.
for trial in range(48):
    sizes = [2, 3, 6, 12]
    order = list(range(4))
    rng.shuffle(order)
    stride = 5
    offsets = [0]*4
    for k,j in enumerate(order):
        offsets[j] = k
    blocks, mags = [], []
    for j,n in enumerate(sizes):
        source_exponents = [100*j + stride*i for i in range(n)]
        keep = [i for i in range(n) if i==0 or rng.random()>.2]
        if len(keep)<max(2,(n+1)//2):
            keep = list(range(max(2,(n+1)//2)))
        shift = 500 + offsets[j] - 100*j
        m = 4**shift
        image = [m*4**source_exponents[i] for i in keep]
        blocks.append(image); mags.append(m)
    flat = sorted(x for b in blocks for x in b)
    assert_b3(flat)
    cuts = [1] + [x+delta for x in flat for delta in (-1,0,1)]
    thresholds = [1] + mags + [m-1 for m in mags]
    audit(sizes,blocks,mags,cuts,thresholds)
    checks['genuine interleaved systems'] += 1

# Arbitrary injective affine images (not necessarily globally B3) exercise
# the deterministic counting portion independently of the guard/rigidity part.
for trial in range(240):
    sizes = [2, 3, 5, 10]
    blocks, mags, occupied = [], [], set()
    for n in sizes:
        k = rng.randint(max(2,(n+1)//2),n)
        source = [4**i for i in range(k)]
        m = rng.randint(1,400)
        if trial%4==0:
            m *= 10**7
        sign = rng.choice([-1,1])
        raw = [sign*m*a for a in source]
        off = 1-min(raw)+rng.randint(0,3000)
        while any(a+off in occupied for a in raw):
            off += 1
        image = [a+off for a in raw]
        occupied.update(image)
        blocks.append(image); mags.append(m)
    cuts = [1,100,1000,10**5,10**7] + [x+d for b in blocks for x in b for d in (-1,0,1)]
    cuts += [rng.randint(1,max(occupied)) for _ in range(10)]
    audit(sizes,blocks,mags,cuts,[1,10,100,1000]+mags)
    checks['arbitrary injective systems'] += 1

assert checks['overlapping cuts']>0 and checks['extreme singleton checks']>0
assert checks['nonempty complete bounds']>0
print(dict(checks))
