"""Finite independent checks for RankBalancedDiscrepancies.md. Python 3, standard library."""
from collections import defaultdict
from itertools import combinations, combinations_with_replacement
from math import comb
import json


def certify(sites):
    assert list(sites) == sorted(set(sites))
    sums = {a+b+c for a, b, c in combinations_with_replacement(sites, 3)}
    assert len(sums) == comb(len(sites)+2, 3)
    return len(sums)


def moment(q):
    # F_q moments t,t^2,t^3 with a carry-free radix, sorted by physical height.
    base = 3*q
    return sorted(t + base*(t*t % q) + base**2*(t**3 % q) for t in range(q))


def planted(n, d):
    base = 32
    sites = []
    for j in range(n):
        x, y, z = (base**(3*j+i) for i in (1, 2, 3))
        sites.extend((z, z+x, z+y, z+y+x+d))
    return sites


def check_fibres(records):
    large = 0
    matches = {}
    for d, items in records.items():
        pos, neg, used = set(), set(), set()
        touched = 0
        for p, n in items:
            assert len(set(p+n)) == 4
            assert not pos.intersection(p) and not neg.intersection(n)
            pos.update(p)
            neg.update(n)
            if not used.intersection(p+n):
                used.update(p+n)
                touched += 1
        assert 5*touched >= len(items)
        matches[d] = touched
        large = max(large, len(items))
    return large, matches


def read_record(sites, old, i, j, k):
    r = (i, i+k, j, j+k)
    assert r[0] < r[1] < r[2] < r[3] and r[0]+r[3] == r[1]+r[2]
    a, b, c, e = (sites[v] for v in r)
    d = b+c-a-e
    assert d != 0 and abs(d) not in old
    pp, nn = (b,c), (a,e)
    return r, abs(d), (pp, nn) if d > 0 else (nn, pp)


def finite(sites):
    triples = certify(sites)
    old = {y-x for x,y in combinations(sites, 2)}
    counters = defaultdict(int)
    histogram = defaultdict(list)
    balanced = set()
    for i in range(len(sites)):
        for k in range(1, (len(sites)-i+1)//2):
            for j in range(i+k+1, len(sites)-k):
                r, d, record = read_record(sites, old, i, j, k)
                assert r not in balanced
                balanced.add(r)
                histogram[d].append(record)
    biggest, matches = check_fibres(histogram)
    assert sum(map(len, histogram.values())) == len(balanced)
    for h in [max(2,sites[-1]//v) for v in (3, 9, 24)]:
        for stride in (1, 3, 5):
            for palette in (1, 2, 4):
                for mode in (0, 1):
                    result = defaultdict(list)
                    for m in (2,4,8,16,32):
                        for k in range(1, min(m,5)+1):
                            if 2*m+k >= len(sites):
                                continue
                            starts = range(m,2*m)
                            allgaps = [sites[i+k]-sites[i] for i in starts]
                            assert sum(allgaps) <= k*(sites[2*m+k]-sites[m])
                            saved = [i for i in starts if (i+3*k+mode)%7 != 0]
                            if not saved:
                                continue
                            limit = max(1, 2*k*(sites[2*m+k]-sites[m])//len(saved))
                            bins = defaultdict(list)
                            for i in saved:
                                g = sites[i+k]-sites[i]
                                if g <= limit:
                                    colour = (i*i+g//(1+k)+mode*(i//2))%palette
                                    bins[(g%stride,g//h,colour)].append(i)
                            R = sum(map(len,bins.values()))
                            assert 2*R >= len(saved)
                            B = palette*stride*(1+limit//h)
                            Y = k+1
                            keep = 0
                            for cell in bins.values():
                                for i,j in combinations(cell, 2):
                                    if j-i <= Y:
                                        continue
                                    _, d, record = read_record(sites, old, i, j, k)
                                    assert 0 < d < h and d%stride == 0
                                    result[d].append(record)
                                    keep += 1
                            assert 2*B*(keep + m*Y) >= R*(R-B)
                            counters['cellBounds'] += 1
                            counters['admittedRecords'] += keep
                    check_fibres(result)
                    counters['markedFamilies'] += 1
    return dict(sites=len(sites), tripleSums=triples, balancedQuartets=len(balanced),
                distinctDiscrepancies=len(histogram), largestFibre=biggest,
                largestGreedyMatching=max(matches.values(), default=0), **counters)


fixture = planted(12, 3)
certify(fixture)
native = {b-a for a,b in combinations(fixture,2)}
specific = defaultdict(list)
for i in range(0,len(fixture),4):
    _, d, record = read_record(fixture,native,i,i+2,1)
    specific[d].append(record)
assert check_fibres(specific) == (12, {3:12})
report = {'moment31':finite(moment(31)), 'moment67':finite(moment(67)),
          'digitFixture':finite(fixture), 'plantedDiscrepancy':3, 'plantedDisjointQuartets':12}
print(json.dumps(report, indent=2))
