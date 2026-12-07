"""Exact finite checks for the C4-free pair-sum extraction and native/non-native readout."""
from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement
from pathlib import Path
import json
import random


def sites(p):
    assert all(p % d for d in range(2,int(p**0.5)+1))
    b=3*p-2
    return sorted(x+b*(x*x%p)+b*b*(x**3%p) for x in range(p))


def multiply(a,b,q):
    if q==1:
        return 0
    modulus={2:3,4:7,8:11,16:19,32:37}[q]
    out=0
    while b:
        if b&1:
            out^=a
        a<<=1
        if a&q:
            a^=modulus
        b>>=1
    return out


def block(row,M,rng):
    points=row[5*M//4-1:7*M//4-1]
    assert len(points)==M//2
    rng.shuffle(points)
    q=1
    while 2*(2*q)**2<=len(points):
        q*=2
    neighbors=defaultdict(set)
    records=[]
    for x in range(q):
        for y in range(q):
            a=points[x*q+y]
            for u in range(q):
                v=y^multiply(u,x,q)
                b=points[q*q+u*q+v]
                neighbors[a].add(b)
                neighbors[b].add(a)
                records.append((a+b,min(a,b),max(a,b),M))
    assert len(records)==q**3
    assert all(len(neighbors[a]&neighbors[b])<=1 for a,b in combinations(neighbors,2))
    ordered=sorted(records)
    # A deliberately larger finite threshold exercises deletion in the test rows.
    spacing=max(1,int(M**1.5)//2)
    retained=[]
    for r in ordered:
        if not retained or r[0]-retained[-1][0]>spacing:
            retained.append(r)
    assert len(retained)*2>=len(ordered)
    return ordered,retained


def check(row,records):
    D={y-x for x,y in combinations(row,2)}
    assert len(D)==len(row)*(len(row)-1)//2
    assert len({r[0] for r in records})==len(records)
    hist=Counter()
    nonnative=[]
    native_records=0
    for (s,a,b,_),(v,c,d,_) in combinations(sorted(records),2):
        t=v-s
        hist[t]+=1
        intersection={a,b}&{c,d}
        if t in D:
            assert len(intersection)==1
            native_records+=1
        else:
            assert not intersection
            nonnative.append((t,c,d,a,b))
    mult=Counter()
    for t,c,d,a,b in nonnative:
        if hist[t]>=2:
            for key in ((t,1,c),(t,1,d),(t,-1,a),(t,-1,b)):
                mult[key]+=1
                assert mult[key]==1
    return dict(pair_labels=len(records),ordered_positive_comparisons=sum(hist.values()),
                native_comparisons=native_records,maximum_native=max((hist[t] for t in D),default=0),
                maximum_nonnative=max((cnt for t,cnt in hist.items() if t not in D),default=0),
                checked_repeated_target_site_incidence=len(mult),
                distinct_offsets=len(hist))


def main():
    rng=random.Random(472681)
    exhaustive={}
    for p in (17,31,67):
        A=sites(p)
        sums=[sum(triple) for triple in combinations_with_replacement(A,3)]
        assert len(set(sums))==len(sums)
        all_record_count=len(sums)
        exhaustive[p]=dict(sorted_triples=all_record_count)
        if p<=31:
            rec=[(a+b,a,b,1) for a,b in combinations(A,2)]
            exhaustive[p]['full_pair_set']=check(A,rec)
    trials=[]
    for p in (127,257,509):
        A=sites(p)
        for repeat in range(3):
            pre,retained=[],[]
            M=8
            lens=[]
            while 7*M//4<=p:
                u,v=block(A,M,rng)
                pre+=u
                retained+=v
                lens.append([M,len(u),len(v)])
                M*=2
            a=check(A,pre)
            b=check(A,retained)
            assert a['maximum_native']<=1 and b['maximum_native']<=1
            trials.append(dict(prime=p,trial=repeat,ranks=lens,before=a,after=b))
    out=Path(__file__).with_name('pair-sum-logarithmic-sidon-checks.json')
    out.write_text(json.dumps(dict(seed=472681,exhaustive=exhaustive,trials=trials),indent=2)+'\n')
    print('passed',len(trials),sum(t['before']['ordered_positive_comparisons'] for t in trials))


if __name__=='__main__':
    main()
