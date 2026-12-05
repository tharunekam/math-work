"""Corner and cochain checks for the finite 683-edge obstruction."""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import comb


def geometry(n):
    edges=[(x,x | (1<<i)) for i in range(n) for x in range(1<<n) if not x & (1<<i)]
    pos={edge:k for k,edge in enumerate(edges)}
    faces=[]
    for i,j in combinations(range(n),2):
        a,b=1<<i,1<<j
        for x in range(1<<n):
            if x & (a|b):
                continue
            # The first two and last two edges are parallel pairs.
            faces.append([pos[x,x+a],pos[x+b,x+a+b],pos[x,x+b],pos[x+a,x+a+b]])
    return edges,faces


def square_identity():
    n=3
    edges,faces=geometry(n)
    ok=0
    for mask in range(1<<len(edges)):
        bits=[[mask>>e&1 for e in f] for f in faces]
        if any(sum(row)==4 for row in bits):continue
        deg=Counter(v for i,e in enumerate(edges) if mask>>i&1 for v in e)
        empty=sum(not any(row) for row in bits)
        parallel=sum(sum(row)==2 and row[0]==row[1] and row[2]==row[3] for row in bits)
        assert sum((2*deg[x]-n)**2 for x in range(1<<n)) == n*(1<<n)+8*(empty-parallel)
        ok+=1
    assert ok==2902
    return ok


def span(generators):
    pivots={}
    for g in generators:
        while g:
            i=g.bit_length()-1
            if i not in pivots:
                pivots[i]=g
                break
            g^=pivots[i]
    result=[0]
    for g in pivots.values():result.extend([u^g for u in result])
    return result


def four_cube():
    n=4
    edges,faces=geometry(n)
    boundaries=[sum(1<<j for j,f in enumerate(faces) if e in f) for e in range(len(edges))]
    cochains=span(boundaries)
    assert len(cochains)==1<<17 and {u for u in cochains if 0<u.bit_count()<4}==set(boundaries)
    stars=[sum(1<<i for i,e in enumerate(edges) if v in e) for v in range(1<<n)]
    offsets=span(stars)
    assert len(offsets)==1<<15
    base=sum(((x&((y^x)-1)).bit_count()%2)<<i for i,(x,y) in enumerate(edges))
    assert all(sum(base>>e&1 for e in f)%2 for f in faces)
    for off in offsets:
        g=base^off
        for p in (0,1):
            assert sum((2*(g&s).bit_count()-n)**2 for x,s in enumerate(stars)
                       if x.bit_count()%2==p) == n*(1<<(n-1))
    return len(cochains),len(offsets)


def comparisons():
    for t in range(1,5):assert 3*t+comb(t,2)<5*t-1
    for t in range(3,5):assert t+comb(t,2)<5*t-4
    weight=Fraction(683,1020)
    for d,cap in [(2,3),(3,9),(4,24),(5,56),(6,132),(7,304)]:
        assert d*(1<<(d-1))*weight<cap
    assert 76*weight<55 and 188*weight<131 and 1020*weight==683


if __name__=='__main__':
    print('corner identity on square-free Q3 graphs:',square_identity())
    cochains,odds=four_cube()
    print('Q4 square boundaries:',cochains,'odd Q4 signed-moment checks:',odds)
    comparisons()
    print('Q8 root-degree contradictions and all marked-face rational capacities verified')
