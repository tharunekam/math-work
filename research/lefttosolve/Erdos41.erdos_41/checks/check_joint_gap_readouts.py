"""Finite ordinary-integer replay of the simultaneous pair-sum and positive-gap construction."""
from collections import Counter
from itertools import combinations,combinations_with_replacement,product
from pathlib import Path
from random import Random
import json
from check_pair_sum_extraction import sites,multiply


def make(left,right,q,kind,rng):
    rng.shuffle(left)
    rng.shuffle(right)
    out=[]
    for x,y,u in product(range(q),repeat=3):
        a=right[q*u+(y^multiply(u,x,q))]
        b=left[q*x+y]
        assert a>b
        out.append((a+b if kind=='U' else a-b,kind,a,b))
    return out


def hist_delta(a):
    vals=sorted(r[0] for r in a)
    return Counter(y-x for x,y in combinations(vals,2))


def check(p,seed):
    A=sites(p)
    D={b-a for a,b in combinations(A,2)}
    AA={a+b for a,b in combinations_with_replacement(A,2)}
    rng=Random(seed)
    U,V=[],[]
    counts=[]
    for M in (32,128,512,2048):
        if 29*M//16>p:
            break
        B=M//16
        q=1
        while (2*q)**2<=B//2:
            q*=2
        def pool(i):
            return A[i*B-1:(i+1)*B-1]
        halves=[slice(0,B//2),slice(B//2,B)]
        us=[make(pool(24)[part],pool(28)[part],q,'U',rng) for part in halves]
        vs=[make(pool(16)[part],pool(20)[part],q,'V',rng) for part in halves]
        assert min(a[0] for a in us[0])>max(a[0] for a in vs[0])
        records=sorted(us[0]+us[1]+vs[0]+vs[1])
        survivors=[]
        for r in records:
            if not survivors or r[0]-survivors[-1][0]>max(1,int(M**1.5)/3):
                survivors.append(r)
        old_lengths=len(U),len(V)
        U += [r for r in survivors if r[1]=='U']
        V += [r for r in survivors if r[1]=='V']
        sizes=(len(U)-old_lengths[0],len(V)-old_lengths[1])
        assert all(len(set(sub)&set(survivors))*2>=q**3 for sub in us+vs)
        counts.append([M,q,*sizes])
    u=[r[0] for r in U]
    v=[r[0] for r in V]
    assert len(set(u+v))==len(u)+len(v)
    hU,hV=hist_delta(U),hist_delta(V)
    assert all(hU[t]<=1 and hV[t]<=1 for t in D)
    plus=Counter(a+b for a,b in product(u,v))
    minus=Counter(a-b for a,b in product(u,v))
    gap2=Counter(a+b for a,b in combinations_with_replacement(v,2))
    assert AA.isdisjoint(plus) and AA.isdisjoint(minus)
    assert D.isdisjoint(gap2)
    total=hist_delta(U+V)
    return dict(prime=p,seed=seed,block_sizes=counts,full_union_comparisons=sum(total.values()),
                max_union_multiplicity=max(total.values(),default=0),max_U_native=max((hU[t] for t in D),default=0),
                max_V_native=max((hV[t] for t in D),default=0),
                gap_sum_distinct=len(gap2),mixed_sum_distinct=len(plus),mixed_difference_distinct=len(minus),
                tested_mixed_equalities=2*len(u)*len(v),gap_sum_pairs=sum(gap2.values()),
                mixed_sum_energy=sum(n*n for n in plus.values()),mixed_difference_energy=sum(n*n for n in minus.values()))


def main():
    data=[check(p,768100+j) for p in (127,509,1031) for j in range(3)]
    out=Path(__file__).with_name('joint-gap-readout-checks.json')
    out.write_text(json.dumps(data,indent=2)+'\n')
    print('passed',sum(x['full_union_comparisons'] for x in data),
          sum(x['tested_mixed_equalities'] for x in data),sum(x['gap_sum_pairs'] for x in data))


if __name__=='__main__':
    main()
