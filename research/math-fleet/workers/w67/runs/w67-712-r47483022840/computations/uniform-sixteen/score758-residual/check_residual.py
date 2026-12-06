"""Independent exact degree and hole-geometry check for E=333, A=92 on 16 points."""
from collections import defaultdict
from functools import cache
from itertools import combinations, product
import sys


@cache
def patterns(h):
    def visit(n,low,total,squares,prefix):
        if n==0:
            if total==0 and squares==0:
                yield prefix
            return
        for u in range(low,4):
            if u*u<=squares and n*u<=total:
                yield from visit(n-1,u,total-u,squares-u*u,prefix+(u,))
    return tuple(visit(16,-3,-4,18-2*h,()))


@cache
def point(pattern,h_i,blank):
    result=[]
    for u in set(pattern):
        others=list(pattern)
        others.remove(u)
        subset={(0,0)}
        for w in others:
            subset |= {(k+1,s+w) for k,s in subset}
        degree=9-blank-u
        base=5*blank-17-h_i-u*(u+1)//2
        choices=tuple(g for g in range(8) if (degree,base-g) in subset)
        if choices: result.append((u,choices))
    return tuple(result)


@cache
def outsider_weights(others,exempt):
    # Each outsider may send 0 to 3 arcs. Up to exempt arbitrary outsiders may
    # send fewer than 2. Bit w+4*d represents signed weight w at arc count d.
    states={(0,0):1}
    for u in others:
        new=defaultdict(int)
        for (d,scarce),values in states.items():
            for r in range(4):
                n=scarce+(r<2)
                if n<=exempt: new[d+r,n] |= values<<((u+4)*r)
        states=new
    result=defaultdict(int)
    for (d,n),values in states.items(): result[d] |= values
    return dict(result)


@cache
def feasible(pattern,types,exempt):
    for data in product(*(point(pattern,h,b) for h,b in types)):
        us=[u for u,gs in data]
        degree=27-sum(b for h,b in types)-sum(us)
        if degree<2*(13-exempt): continue
        others=list(pattern)
        for u in us:
            if u not in others: break
            others.remove(u)
        else:
            bits=outsider_weights(tuple(others),exempt).get(degree,0)
            for gs in product(*(choices for u,choices in data)):
                w=sum(5*b-17-h-u*(u+1)//2-g for (h,b),u,g in zip(types,us,gs))
                bit=w+4*degree
                if bit>=0 and bits>>bit & 1: return True
    return False


@cache
def possible(h,incidences,exempt):
    for blank in product(range(2,6),repeat=3):
        types=tuple(sorted(zip(incidences,blank)))
        if any(feasible(p,types,exempt) for p in patterns(h)): return True
    return False


TRIPLES=tuple((i,j,k,(1<<i)|(1<<j)|(1<<k)) for i,j,k in combinations(range(16),3))
EXPECTED={4:(66,1,0,0),5:(445,8,0,0),6:(4277,149,0,0),7:(53286,4148,10,0)}


def evaluate(h,row):
    target=(1<<h)-1
    incidence=tuple(m.bit_count() for m in row)
    if max(incidence)>h-3: return 0
    if any(row[i]|row[j]|row[k]==target for i,j,k,t in TRIPLES):return 0
    holes=tuple(sum(1<<i for i,m in enumerate(row) if m&(1<<q))for q in range(h))
    assert len(set(holes))==h and all(t.bit_count()==3 for t in holes)
    f=list(holes)
    for i,j,k,t in TRIPLES:
        if t in holes:continue
        ex=0
        for hole in holes:
            if (hole&t).bit_count()==2:ex|=hole&~t
        if possible(h,tuple(sorted((incidence[i],incidence[j],incidence[k]))),ex.bit_count()):
            f.append(t)
    if len(f)<13:return 1
    if any(sum(not(t&(1<<i)) for t in f)<9 for i in range(16)):return 2
    return 3


if __name__=='__main__':
    h=int(sys.argv[1])
    stages=[0]*4
    for l in sys.stdin:
        row=tuple(map(int,l.split()))
        assert len(row)==16
        n=evaluate(h,row)
        for j in range(n+1):stages[j]+=1
    assert tuple(stages)==EXPECTED[h],(h,stages)
    print(f"h={h}, {len(patterns(h))} signed histograms, stages {stages}")
