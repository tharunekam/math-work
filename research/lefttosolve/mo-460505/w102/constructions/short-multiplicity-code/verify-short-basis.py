"""Exact sign enumeration and integer layer check for the short-basis inequalities."""
from functools import lru_cache
from itertools import combinations, product
import json

signs=list(product([-1,1],repeat=7))
four=list(combinations(range(7),4))
rows=[]
for m in range(3,8):
    active=tuple(range(m))
    for twists in product([-1,1],repeat=m):
        values=[sum(e[j]*twists[j] for j in active)%3==0 for e in signs]
        mean=sum(values)//2
        max_four=0
        for I in four:
            c=sum(q*(e[I[0]]*e[I[1]]*e[I[2]]*e[I[3]]) for e,q in zip(signs,values))
            assert c%2==0
            c//=2
            if set(I)<=set(active):
                assert abs(c)==6*64//(2**m)
                max_four=max(max_four,abs(c))
            else:assert c==0
        assert mean=={3:16,4:24,5:20,6:22,7:21}[m]
    rows.append([m,mean,max_four])
parity=[]
for u,v in combinations(product([-1,1],repeat=4),2):
    p=sum(a!=b for a,b in zip(u,v))
    if p%2:
        assert min(p,4-p)==1
        parity.append([u,v])
def minimum_rank(i,n,tail,m):
    cap=[0,1,2,4,10,m,m,m]
    flat=[0,12,24,36,39,51,75,108]
    for r in range(8):
        if n<r or n>cap[r] or i*n+tail>flat[r]:continue
        if r<7:
            extend=6-r
            if m-n<7-r or (i-1)*(m-n-extend)<33 or i*n+tail+extend>75:continue
        return r
    return 8
def profiles(m):
    found=[]
    def extend(i,prev,tail,spent,ns):
        if i==0:
            if tail==108:found.append(ns)
            return
        lo=m if i==1 else prev
        for n in range(lo,m+1):
            t=tail+n
            if t+(i-1)*n>108 or t+(i-1)*m<108:continue
            r=minimum_rank(i,n,tail,m)
            if r==8 or spent+i*r>42:continue
            extend(i-1,n,t,spent+r,ns+[n])
    extend(12,0,0,0,[])
    return found
by_m={m:profiles(m) for m in range(7,20)}
assert all(not by_m[m] for m in range(7,18))
assert by_m[18]==[[0]*6+[18]*6]
assert len(by_m[19])==11
weight_profiles=[]
for profile in by_m[19]:
    ws=[12-j for j,n in enumerate(profile) for _ in range(n-(profile[j-1] if j else 0))]
    residues=[x%3 for x in ws if x%3]
    if not residues:
        assert sorted(ws)==[3]*2+[6]*17
        reason='weighted four-sign equality'
    elif len(residues)<=7:
        reason='nonempty short cap cannot be totally isotropic at that length'
    else:
        assert sorted(ws)==[5]*7+[6]*11+[7]
        assert sum(x==2 for x in residues)%2==1
        reason='nonsplit eight-dimensional ternary diagonal form'
    weight_profiles.append([dict(sorted((w,ws.count(w)) for w in set(ws))),reason])
uniform=[]
for n3,n5,n6,n7 in product(range(12),repeat=4):
    n4=11-n3-n5-n6-n7
    if n4<=0:continue
    G=8-8*n3-4*n5-2*n6-3*n7
    if G>=0 and 24<=G+12*n5+6*n6+3*n7:
        assert G==0 and n3==n7==0 and 2*n5+n6==4
        uniform.append([n3,n4,n5,n6,n7])
assert sorted(uniform)==sorted([[0,9,2,0,0],[0,8,1,2,0],[0,7,0,4,0]])
print(json.dumps(dict(sign_forms=len(signs),test_support_orientations=sum(2**m for m in range(3,8)),
                      mean_and_fourier_scaled_by_64=rows,opposite_four_sign_products_checked=len(parity),
                      cap_basis_weight_upper=42,feasible_layer_profiles_before_uniform_exclusion={
                          m:len(v) for m,v in by_m.items()},only_eighteen_profile=by_m[18][0],
                      remaining_uniform_support_size_cases=uniform,nineteen_weight_profiles=weight_profiles,positive_support_lower=20),indent=2))
