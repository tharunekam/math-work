"""Replay the integer certificates for prescribed dyadic blocks through scale 122."""
from itertools import product
from math import comb, isqrt
from review_bands import certificate, required_count as quota, seed

SMALL_P = 34_500_001
OLD = 322_000_000_000_000
P = 552_000_000_000_073
M = 374_000_000_000_000
W = M//2-1
H = 2**35
ORDER = [71,70,69,68,67,66,65,64,63,62,61,60,59,58,57,42,56,43,55,54,44,53,45,52,46,51,50,47,49,48]


def div_up(x, y):
    return (x+y-1)//y


def root_up(x):
    s = isqrt(x)
    return s + (s*s < x)


def prefix():
    certs = {}
    width = max(block[-1]-block[0] for block in seed())
    for low, high, q in [(23,28,67),(29,41,3067)]:
        certificate(q, certs)
        assert width < q
        start = 0
        for j in range(low, high+1):
            end = start+quota(j)-1
            assert end < q
            diameter = 2*q*(end-start)+end**2%q-start**2%q
            assert 0 <= diameter < 1 << j
            width = max(width, diameter)
            start = end+1
    assert width == 4_918_589 and width <= OLD
    certificate(SMALL_P,certs)
    certificate(P,certs)
    assert sorted(ORDER) == list(range(42,72))
    vertices = SMALL_P-1
    modulus = SMALL_P*vertices
    forbidden = sum(comb(quota(j),2) for j in range(42))
    margins = []
    for j in ORDER:
        independent = max(vertices-forbidden, div_up(vertices**2,vertices+2*forbidden))
        supply = div_up(min(1<<j,OLD+1,modulus)*independent,modulus)
        margins.append(supply-quota(j))
        vertices -= quota(j)
    assert min(margins) >= 0
    print('prefix min slack, old diameter:',min(margins),OLD)
    print('large prime, Lucas certificate:',P,certs[P])


def early():
    assert P % 4 == 1 and 2*W < M and 2*M-W > OLD
    k = quota(72)
    assert k*k < P and k*k-1 <= W and M-2*k > OLD
    assert 0 <= M*(k-1)+1-k*k < 1<<72
    middle = (P-1)//2
    left = -(quota(73)//2)
    right = left+quota(73)-1
    constant = (3*P+1)//4
    spread = max(t*(t-1) for t in (left,right))
    assert 0 <= spread <= W and constant+spread < P and M+2*left > OLD
    assert 0 <= M*(right-left)+right*(right-1)-left*(left-1) < 1<<73
    assert middle+right < P-k
    length = ((1<<74)-1-W)//M+1
    assert M*(length-1)+W < 1<<74 and 2*length+W < P
    spans = []
    for n in range((length-1)**2//P+1):
        lo = root_up(n*P)
        hi = min(length-1,isqrt(n*P+W))
        if lo <= hi:
            spans.append((lo,hi))
    available = sum(hi-lo+1 for lo,hi in spans)
    assert available >= quota(74)
    print('scale 74, window, supply, required:',length,available,quota(74))
    print('scale 74 index intervals:',spans)
    start = length
    broad = (M*(P-1)+W).bit_length()
    assert max((b+1)*P//3-b*P//3-1 for b in range(3)) <= W
    for j in range(75,broad):
        width = 3*(quota(j)-1)+1
        assert M*(width-1)+W < 1 << j
        start += width
        assert 2*start+1+W < P and start < middle+left
    used = sum(quota(j) for j in range(72,broad))
    print('first unrestricted scale, early used ranks:',broad,used)
    return broad,used


def error(x,y):
    return 6*H+div_up(root_up(x*y*P),H)


def large(broad,used):
    assert H <= P
    required = [[] for _ in range(3)]
    load = [0]*3
    for j in reversed(range(broad,123)):
        idx = min(range(3),key=load.__getitem__)
        load[idx] += quota(j)
        required[idx].append(j)
    for b in range(3):
        n = (b+1)*P//3-b*P//3
        free = n-error(P,n)-used
        length = n-(M-OLD)
        assert 1 <= length <= n
        edges = div_up(length**2,P)+error(length,length)
        independent = free-edges
        assert sum(quota(j) for j in required[b]) == load[b] <= free
        assert max(quota(j) for j in required[b]) <= independent
        print('third, available, bad edges, independent, load, scales:',
              b,free,edges,independent,load[b],required[b])
    print('last block, total:',quota(122),sum(quota(j) for j in range(123)))


def small_checks():
    moments = path_cases = 0
    for p in [5,7,11,13,17,19]:
        for h in [1,2,3,5]:
            values = [sum(((x+a)**2-y-b)%p==0 for a in range(h) for b in range(h))
                      for x in range(p) for y in range(p)]
            assert sum((p*t-h*h)**2 for t in values)==p*p*h*h*(p-h)
            moments += 1
    for n in range(1,9):
        for bits in product([False,True],repeat=n-1):
            lengths = [1]
            for edge in bits:
                if edge:
                    lengths[-1]+=1
                else:
                    lengths.append(1)
            alpha = sum((length+1)//2 for length in lengths)
            achievable = set()
            for labels in product(range(3),repeat=n):
                if all(not edge or labels[i]!=labels[i+1] for i,edge in enumerate(bits)):
                    achievable.add(tuple(labels.count(c) for c in range(3)))
            for a in range(n+1):
                for b in range(n-a+1):
                    sizes = (a,b,n-a-b)
                    assert (max(sizes)<=alpha)==(sizes in achievable)
                    path_cases += 1
    print('small exact smoothing moments, three-color forest quotas:',moments,path_cases)


if __name__ == '__main__':
    prefix()
    large(*early())
    small_checks()
