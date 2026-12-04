"""Completed noncorner faces of a lacunary ternary smooth box at a few existing smooth partition centers."""
from pathlib import Path
from itertools import combinations,product
from math import gcd
from functools import reduce
from collections import Counter
import json,sys
p=Path(__file__).resolve().parent
primes=(2,3,5,7,11,13,17,19,23,29,31,37)
def test(y,M):
    allowed={1}
    for q in primes:
        if q>y:break
        old=tuple(allowed);power=q
        while power<=2*M:
            allowed.update(k*power for k in old if k*power<=2*M);power*=q
    delta=sorted({w-M for w in allowed if M<w<2*M and 2*M-w in allowed})
    checked=0;depths=Counter();strong=Counter();best=[];records=[]
    def branch(tup,total,prefix,open_side,lo):
        # The interior checker uses only complete sign words with some zero.
        nonlocal checked,best
        for j in range(lo,len(delta)):
            w=delta[j]
            if tup and w<=2*total:continue
            if total+w>=M:break
            checked+=1
            if checked>4000000:raise RuntimeError('pilot budget exceeded')
            if any(k-w not in allowed or k+w not in allowed for k in open_side):continue
            new=tup+(w,);d=len(new);depths[d]+=1
            if len(best)<d:best=list(new)
            if d>=3:
                scale=reduce(gcd,(M,*new));records.append([M//scale,*[w//scale for w in new]])
            corner_ok=all(k-w in allowed and k+w in allowed for k in prefix if k not in open_side)
            if not corner_ok or d>=6:continue
            strong[d]+=1
            full=sorted({k+shift for k in prefix for shift in[-w,0,w]})
            earlier=set(prefix);side=earlier|{k+sign*w for k in open_side for sign in[-1,1]}
            branch(new,total+w,full,side,j+1)
    branch(tuple(),0,[M],set(),0)
    A=sorted(M+sum(s*d for s,d in zip(sign,best))for sign in product([-1,1],repeat=len(best)))
    assert len(A)==len(set(A))==2**len(best) and min(A)>0
    g=reduce(gcd,A);A=[a//g for a in A]
    highest={}
    for a,b in combinations(A,2):
        s=a+b;z=s//gcd(a,b)
        for q in primes:
            if q>y:break
            e=0
            while z%q==0:z//=q;e+=1
            if e:highest[q]=max(highest.get(q,0),q**e)
            while s%q==0:s//=q
        assert s==z==1
    return dict(y=y,center=M,dimensions_considered='1 through 6; exact lacunary search',delta_count=len(delta),checked=checked,valid_by_dim=dict(depths),fully_smooth_prefixes=dict(strong),normalized_nontrivial_faces=records,strongest_deltas=best,positive_primitive_witness=A,max_primitive_prime_powers=highest)
if __name__=='__main__':
    out=[]
    for y,M in [(19,28561),(29,130321),(37,279841),(37,371293),(37,707281)]:
        x=test(y,M);out.append(x);print(y,M,x['delta_count'],x['valid_by_dim'],x['strongest_deltas'],flush=True)
    (p/'finite.json').write_text(json.dumps(out,indent=2)+'\n')
