"""Price square inventories against an exact integer separator for a prefix cover."""
from concurrent.futures import ThreadPoolExecutor
from collections import Counter
from math import isqrt
import subprocess
import numpy as np


def priced_candidates(weights, max_side, max_order, attempts, seed=314229, min_order=7):
    """For each area and order keep a cheapest 0/1 subset, varying only the search objective.

    Retained candidates always have negative cost under the original integer
    weights. Signed costs, zero prices and both 64-bit label words are supported.
    """
    n=len(weights)
    if not 1<=n<=126 or not min_order<=max_order<=32: raise ValueError('Label/order limit')
    if not max_side%2==0: raise ValueError('Expected an even maximum square side')
    area=max_side**2//2
    bound=max(1,max(abs(v) for v in weights));true=np.array(weights,dtype=np.float64)/bound
    rng=np.random.default_rng(seed)
    cases={}
    for attempt in range(attempts):
        score=true.copy()
        allowed=np.ones(n,dtype=bool)
        mandatory=[]
        if attempt:
            scale=(.015,.07,.20,.45)[(attempt-1)%4]
            score+=rng.uniform(-scale,scale,n)
            allowed=rng.random(n)>(0.,.08,.21,.34)[attempt%4]
            if attempt%3:
                small=min(n,1+int(np.sqrt(n))*2)
                mandatory=[int(rng.integers(0,small))]
                if attempt%5==0:
                    mandatory=list(set(mandatory+[int(rng.integers(small,n))])) if small<n else mandatory
        root_area=sum((i+1)*(i+2)//2 for i in mandatory)
        if root_area>area:continue
        shape=(max_order+1,area+1)
        val=np.full(shape,np.inf);low=np.zeros(shape,np.uint64);high=np.zeros(shape,np.uint64)
        count=len(mandatory);val[count,root_area]=sum(score[i] for i in mandatory)
        for i in mandatory:
            allowed[i]=False
            if i<64:low[count,root_area]|=np.uint64(1)<<np.uint64(i)
            else:high[count,root_area]|=np.uint64(1)<<np.uint64(i-64)
        processed=count
        for i in rng.permutation(n):
            if not allowed[i]: continue
            i=int(i);k=i+1;a=k*(k+1)//2
            if a>area:continue
            bit=np.uint64(1)<<np.uint64(i%64)
            for c in range(min(max_order,processed+1),count,-1):
                candidate=val[c-1,:-a]+score[i]
                dest=val[c,a:];take=candidate<dest
                if not take.any():continue
                dest[take]=candidate[take]
                origlo=low[c-1,:-a][take];orighi=high[c-1,:-a][take]
                low[c,a:][take]=origlo|bit if i<64 else origlo
                high[c,a:][take]=orighi|bit if i>=64 else orighi
            processed+=1
        for s in range(2,max_side+1,2):
            a=s*s//2
            for c in range(min_order,max_order+1):
                if not np.isfinite(val[c,a]):continue
                m=int(low[c,a])|(int(high[c,a])<<64)
                if m.bit_length()>=s or m in cases:continue
                labels=[k for k in range(1,n+1) if m>>(k-1)&1]
                exact=sum(weights[k-1] for k in labels)
                assert len(labels)==c and sum(k*(k+1) for k in labels)==s*s
                if exact>=0:continue
                # The alternating-column and alternating-row sums of the
                # complete square vanish. Both require a signed partition
                # of weights ceil(k/2), after a 45-degree basis change.
                sub=1;tot=0
                for k in labels:
                    w=(k+1)//2;sub|=sub<<w;tot+=w
                if tot%2 or not (sub>>(tot//2)&1):continue
                cases[m]=s,exact
    return cases


def verify(side,labels,tiles):
    from itertools import combinations
    assert sorted(t[0] for t in tiles)==labels and sum(w*h for k,x,y,w,h in tiles)==side**2
    assert all(min(w,h)==k and abs(w-h)==1 and min(x,y)>=0 and x+w<=side and y+h<=side for k,x,y,w,h in tiles)
    assert all(x+w<=X or X+W<=x or y+h<=Y or Y+H<=y for (_,x,y,w,h),(_,X,Y,W,H) in combinations(tiles,2))


def search(cases,weights,run,limit,budget):
    # Stratify by order so high candidate multiplicity at one order does
    # not starve the other admissible order classes.
    by={}
    for m,(s,v) in cases.items():by.setdefault(m.bit_count(),[]).append((v,m,s))
    for rows in by.values():rows.sort()
    selected=[]
    for i in range(max(map(len,by.values()),default=0)):
        for c in sorted(by):
            if i<len(by[c]):selected.append(by[c][i])
            if len(selected)>=limit:break
        if len(selected)>=limit:break
    def solve(z):
        value,m,s=z;ks=[k for k in range(1,len(weights)+1) if m>>(k-1)&1]
        lines=run(s,budget,ks)
        st,count=lines[0].split()
        result=dict(side=s,mask=str(m),cost=value,status=st,nodes=int(count))
        if st=='WITNESS':
            tiles=[list(map(int,row.split())) for row in lines[1:]];verify(s,ks,tiles);result['tiles']=tiles
        return result
    with ThreadPoolExecutor(2) as pool:
        yield from pool.map(solve,selected)
