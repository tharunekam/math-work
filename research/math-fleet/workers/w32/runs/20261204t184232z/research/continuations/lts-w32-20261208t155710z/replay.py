"""Independent direct norm table; no CRT or line-solution equations for exact counts."""
from itertools import combinations
from collections import Counter
from math import gcd,isqrt,prod
import json
import bisector_exact as source

def replay(ps,T):
    A,B=source.coordinates(ps,T); n=len(A); full=A+B; q=prod(ps)
    assert len(full)==len(set(full))
    # For small q, independently reconstruct from every integer row in the disk.
    if q*T<100000:
        R=isqrt(q*T); direct=set()
        for x in range(-R,R+1):
            Y=isqrt(q*T-x*x)
            for y in range(-Y,Y+1):
                v=x*x+y*y
                if v and v%q==0:direct.add((x,y))
        assert direct==set(full)
    # For large q, enumerate each permitted norm circle by solving y²=q*k-x².
    else:
        direct=set()
        for k in range(1,T+1):
            v=q*k
            for x in range(-isqrt(v),isqrt(v)+1):
                y=isqrt(v-x*x)
                if y*y==v-x*x: direct.update(((x,y),(x,-y)))
        assert direct==set(full)
    # Each row groups labels via sorting, rather than the CRT implementation's dictionaries.
    pal=set(); hits=Counter(); fullhits=Counter(); mx=0
    from itertools import groupby
    for i,(x,y) in enumerate(full):
        row=sorted(((x-u)**2+(y-v)**2,j) for j,(u,v) in enumerate(B))
        for z,grp in groupby(row,key=lambda p:p[0]):
            js=[j for _,j in grp]
            fullhits.update(combinations(js,2))
            if i<n:
                pal.add(z);hits.update(combinations(js,2));mx=max(mx,len(js))
    total=0; roots_checked=0
    for i,j in combinations(range(n),2):
        ex,cap,F,counts,L=source.certificate(ps,q,T,B[i],B[j],brute_roots=True)
        assert fullhits[i,j]==ex and hits[i,j]<=cap
        total+=ex;roots_checked+=sum(ps[k] for k in range(len(counts)))
    return dict(ps=ps,T=T,n=n,K=len(pal),gcd=gcd(*pal),mixed_pairs=n*n,full_pin_rows=2*n,exact_line_counts_checked=n*(n-1)//2,actual_collision_incidence=sum(hits.values()),exact_untruncated_line_sum=total,maxfiber=mx,local_residue_checks=roots_checked)
if __name__=='__main__':print(json.dumps([replay(ps,T) for ps,T in [([5,13],20),([5,13,17],24),([5,13,101,109],8),([5,13,17,101,109,113],3)]],indent=2))
