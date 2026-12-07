"""Check proper pair-pattern readout, disjoint matchings and annular lower counts exactly."""
from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement
from math import comb
import json

from check_sharp_noisy_defects import bose


def audit(row,H,s):
    pairs={a+b:(a,b) for a,b in combinations(row,2)}
    assert len(pairs)==comb(len(row),2)
    D={a-b for a in row for b in row}
    bins=defaultdict(list)
    for t,ab in pairs.items():
        if H*s<t<=H**2:
            bins[t//(H*s),t%s].append((t,ab))
    records=defaultdict(list)
    count=checked_heavy=0
    for cell in bins.values():
        m=len(cell)
        deg=Counter(i for _,ab in cell for i in ab)
        d=max(deg.values())
        assert comb(d+2,3)<=3*H
        local=0
        for (x,a),(y,b),(z,c) in combinations(sorted(cell),3):
            six=frozenset(a+b+c)
            if len(six)!=6:continue
            offs=((y-x)//s,(z-x)//s)
            assert 0<offs[0]<offs[1]<H and all(t not in D for t in (y-x,z-x,z-y))
            records[offs].append((x,six))
            local+=1
        if m>=8*d:
            assert 24*local>=m**3
            checked_heavy+=1
        count+=local
    matches=largest=0
    for (u,v),occ in records.items():
        degrees=Counter(i for _,sites in occ for i in sites)
        assert max(degrees.values())<=3
        marked=set(); origins=[]
        for t,sites in occ:
            if marked.isdisjoint(sites):
                marked.update(sites)
                origins.append(t)
        assert 13*len(origins)>=len(occ)
        labels=[t+k for t in origins for k in (0,s*u,s*v)]
        assert len({label+i for label in labels for i in row})==len(labels)*len(row)
        matches+=len(origins);largest=max(largest,len(origins))
    return dict(sites=len(row),H=H,stride=s,countedRecords=count,patterns=len(records),
                totalDisjointMatchingSizes=matches,largestMatching=largest,heavyCells=checked_heavy)


def planted(l):
    M=16
    base=M**(4*l+5)
    row=[];origins=[]
    for j in range(l):
        t=2*base+M**(4*j+4);origins.append(t)
        for k,offset in enumerate((0,1,4)):
            a=base+M**(4*j+k+1)
            row+= [a,t+offset-a]
    sums=list(map(sum,combinations_with_replacement(row,3)))
    assert len(set(sums))==len(sums)
    pairs={a+b:{a,b} for a,b in combinations(row,2)}
    labels=[t+k for t in origins for k in (0,1,4)]
    supports=[pairs[label] for label in labels]
    assert len(set.union(*supports))==6*l
    assert len(set(label+a for label in labels for a in row))==len(labels)*len(row)
    return dict(occurrences=l,pattern=[0,1,4],sites=len(row),distinctTripleSums=len(sums),
                distinctThreeFactorSums=len(labels)*len(row))


def heavy_bin():
    row=bose(17)
    H=3*max(row)
    shifted=[a+2*H for a in row]
    pairs=[(a,b) for a,b in combinations(shifted,2)]
    assert len({(a+b)//H for a,b in pairs})==1 and all(H<a+b<=H**2 for a,b in pairs)
    m=len(pairs); d=len(row)-1
    assert m>=8*d
    count=sum(len(set(a+b+c))==6 for a,b,c in combinations(pairs,3))
    assert count==15*comb(len(row),6) and 24*count>=m**3
    return dict(sites=len(row),edges=m,maximumDegree=d,properThreeMatchings=count)


if __name__=='__main__':
    results=[audit(bose(p),H,s) for p in (17,23) for H in (48,96,240,600) for s in (1,3,7)]
    print(json.dumps(dict(physicalTests=results,planted=planted(8),heavyBin=heavy_bin()),indent=2))
