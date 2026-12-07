"""Independently evaluate residue-field power characters, without discrete logs for the comparison."""
from pathlib import Path
from math import gcd
import json
def factors(n):
    return [p for p in range(2,n+1) if n%p==0 and all(p%i for i in range(2,int(p**.5)+1))]
def rank(mat,p):
    A=[list(r) for r in mat];i=0
    for col in range(len(A[0])):
        k=next((j for j in range(i,len(A)) if A[j][col]%p),None)
        if k is None:continue
        A[i],A[k]=A[k],A[i];pivot=pow(A[i][col],-1,p)
        for j in range(i+1,len(A)):
            ratio=A[j][col]*pivot%p;A[j]=[(a-ratio*b)%p for a,b in zip(A[j],A[i])]
        i+=1
    return i
def run(item):
    inp=json.loads(Path(f'h{item}.json').read_text());p=inp['p'];m=inp['m'];e=(p-1)//m
    assert m*e==p-1
    rows=inp['roots'];F=list(map(int,inp['F']));L=int(inp['L']);H=int(inp['h'])
    # The exporter stores descending powers of s.  Test every ordered affine pair.
    sv=[([pow(i,k,p) for k in range(5)]) for i in range(p)]
    targets=set();n=0
    for s in range(p):
        coef=[c*sv[s][4-k]%p for k,c in enumerate(F)]
        for t in range(p):
            pf=sv[t]
            if (coef[0]+coef[1]*pf[1]+coef[2]*pf[2]+coef[3]*pf[3]+coef[4]*pf[4]-H)%p:continue
            n+=1
            vals=[(L*s-int(r)*t)*pow(int(a),-1,p)%p for r,u,v,a in rows]
            assert 0 not in vals
            targets.add(tuple(pow(v,e,p) for v in vals))
    # Integral exponents are unrestricted, including sign. Project to the m-torsion quotient.
    unit1=[tuple(pow(u,e*i,p) for _,u,_,_ in rows) for i in range(m)]
    unit2=[tuple(pow(v,e*i,p) for _,_,v,_ in rows) for i in range(m)]
    units={tuple(x*y*sign%p for x,y in zip(u,v)) for u in unit1 for v in unit2 for sign in (1,pow(-1,e,p))}
    assert not targets&units
    for ell,character in inp['ranks'].items():
        ell=int(ell);dim=3 if ell==2 else 2
        checked=[]
        for c in character:
            prime=c['p'];root,u,v,_=c['eval'];assert prime%ell==1 and root==c['r']
            gen=next(g for g in range(2,prime) if all(pow(g,(prime-1)//t,prime)!=1 for t in factors(prime-1)))
            vec=c['v'];vals=([-1] if ell==2 else [])+[u,v]
            assert all(pow(v0,(prime-1)//ell,prime)==pow(gen,a0*((prime-1)//ell),prime) for a0,v0 in zip(vec,vals))
            checked.append(vec)
        assert rank(checked,ell)==dim
    print(f'RHS {item}, prime {p}, m={m}, {n} affine pairs, {len(targets)} power images, {len(units)} global unit images, 0 overlaps.')
for h in [1,17161]:run(h)
