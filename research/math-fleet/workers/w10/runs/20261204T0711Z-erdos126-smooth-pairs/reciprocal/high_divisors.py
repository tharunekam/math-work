"""Experimental positive square-divisor matching, restricted to projective heights outside the other search lane."""
from itertools import combinations
from math import prod,gcd,lcm,isqrt
from fractions import Fraction
from pathlib import Path
import json,time

PR=(2,3,5,7,11,13,17,19,23,29,31,37)
def smooth(n,S):
    assert n>0
    for p in S:
        while n%p==0:n//=p
    return n==1

def fractions(factors):
    # Every h|T² maps to q=h/T. Signed prime exponents give each reduced pair just once.
    def rec(i,a,b):
        if i==len(factors):
            if a<b:yield a,b
            return
        p,e=factors[i]
        yield from rec(i+1,a,b)
        z=1
        for _ in range(e):
            z*=p
            yield from rec(i+1,a*z,b)
            yield from rec(i+1,a,b*z)
    yield from rec(0,1,1)

def maximum_clique(nbr):
    # Ordered greedy coloring bounds the remaining clique size. No timing cutoffs.
    best=[];calls=0
    def expand(chosen,pool):
        nonlocal best,calls
        calls+=1
        if len(chosen)>len(best):best=chosen
        verts=[];bounds=[];k=0;rem=pool
        while rem:
            k+=1;available=rem
            while available:
                bit=available&-available;v=bit.bit_length()-1
                verts.append(v);bounds.append(k);rem^=bit;available &=~(bit|nbr[v])
        for v,cap in zip(reversed(verts),reversed(bounds)):
            if len(chosen)+cap<=len(best):return
            expand(chosen+[v],pool&nbr[v]);pool^=1<<v
    expand([], (1<<len(nbr))-1);return best,calls

def trial(exps,y):
    F=list(zip(PR,exps));S=[p for p in PR if p<=y];T=prod(p**e for p,e in F)
    roots=prod(2*e+1 for p,e in F);seen=admitt=checks=0;vertices=[];max_dense=None;all_max=0
    for u,v in fractions(F):
        seen+=1;g=gcd(v+u,v-u);num=(v+u)//g;den=(v-u)//g
        ok=min(num,den)>y and max(num,den)>y**3
        if ok:checks+=1
        if not (smooth(v-u,S) and smooth(v+u,S)):continue
        admitt+=1;all_max=max(all_max,num)
        if min(num,den)>y and (max_dense is None or num>max_dense[0]):max_dense=(num,den)
        if ok:vertices.append((u,v,num,den))
    assert seen==(roots-1)//2
    nbr=[0]*len(vertices)
    for j,(u,v,_,__) in enumerate(vertices):
        for i,(a,b,_,__) in enumerate(vertices[:j]):
            if smooth(b*v-a*u,S):nbr[j]|=1<<i;nbr[i]|=1<<j
    cls,calls=maximum_clique(nbr);chosen=[vertices[i] for i in cls]
    t=T
    U=[T*v//u-T for u,v,*_ in chosen];V=[T-T*u//v for u,v,*_ in chosen]
    for a in U:
        for b in V:assert smooth(a+b,S)
    xs=[Fraction(a,b) for u,v,a,b in chosen];L=lcm(*[q.denominator for q in xs]);A=[int(x*L) for x in xs];G=gcd(*A) if A else 1;A=sorted(x//G for x in A)
    assert all(smooth(a+b,S) for a,b in combinations(A,2))
    return dict(T=T,prime_exponents=F,y=y,signed_divisor_count=roots,one_sided_fractions=seen,before_height=admitt,largest_raw_numerator=all_max,largest_numerator_with_denominator_above_y=max_dense,nonoverlap_height_candidates=checks,positive_rational_vertices=len(vertices),eligible_edges=sum(x.bit_count() for x in nbr)//2,exact_max=len(A),search_nodes=calls,selected_fractions=[str(Fraction(*r[:2])) for r in chosen],positive_vertices=list(map(str,xs)),primitive_A=A)
if __name__=='__main__':
    st=time.monotonic();out=[]
    for ex,y in [((8,6,4,3,2,1),19),((5,3,2,2,1,1,1,1,1),29),((4,3,2,1,1,1,1,1,1,1),37)]:
        r=trial(ex,y);out.append(r);print(y,r['positive_rational_vertices'],r['eligible_edges'],r['exact_max'],flush=True)
    Path(__file__).with_name('high-divisors.json').write_text(json.dumps(dict(rows=out,elapsed_seconds=round(time.monotonic()-st,3),scope='Only all signed divisors for three prescribed T, with height-restricted x; no overall prime-support bound.'),indent=2)+'\n')
