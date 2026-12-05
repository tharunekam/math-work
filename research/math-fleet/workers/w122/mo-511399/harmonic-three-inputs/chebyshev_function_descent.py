from fractions import Fraction as F
from itertools import combinations
from math import prod,lcm
import json
from sympy import Symbol,Poly,factor_list,factorint
from rank_bounds import local,symbol,insert

t=Symbol("t")
N=13*t-4;M=6*(1-13*t*t)
C=144*N**3+144*N*N*M+45*N*M*M+4*M**3
data=[-4*N*M**3,-4*C*M,-N*C]
def run(d):
    roots=[e*d*(1-13*t*t) for e in data] if d else data
    factors=[set() for e in roots]
    for i,j in combinations(range(3),2):
        content,terms=factor_list(roots[i]-roots[j])
        fs=set(int(p) for p in factorint(abs(content)))|{v for v,m in terms}
        factors[i]|=fs;factors[j]|=fs
    S=[-1,*sorted(set.union(*factors),key=str)]
    n=len(S);basis={};rows=[]
    for j,v in enumerate(S[1:],1):
        if v not in factors[0]:insert(basis,1<<j)
        if v not in factors[1]:insert(basis,1<<(n+j))
        if v not in factors[2]:insert(basis,(1<<j)|(1<<(n+j)))
    target=4 if not d else 0
    for f in [F(0),F(1),F(-1),F(2),F(-2),F(3,2),F(-3,2),F(3),F(-3),F(4),F(-4),F(5),F(-5),F(1,2),F(-1,2),F(2,3),F(-2,3),F(1,3),F(-1,3)]:
        ew=[F(Poly(v,t).eval(f)) for v in roots]
        if len(set(ew))<3:continue
        vals=[F(v) if isinstance(v,int)else F(Poly(v,t).eval(f)) for v in S]
        if 0 in vals:continue
        e=[int(v*lcm(*(w.denominator for w in ew))**2)for v in ew]
        vs=[v.numerator*v.denominator for v in vals]
        # Deterministically enumerate all bad-prime residue disks at these modest primes.
        ps=sorted({2}|{p for v in vs if v for p in factorint(abs(v)) if p<50000})
        for p in [0]+ps:
            if p==0:
                dims=1;smallest=min(range(3),key=lambda i:e[i])
                im=[0,int(0!=smallest)+2*int(1!=smallest)];count=0
            else:
                dims,im,count=local(e,p)
            cols=[symbol(v,p)for v in vs];cols+=[v<<dims for v in cols]
            old=len(basis)
            for l in range(1<<(2*dims)):
                if all((l&z).bit_count()%2==0 for z in im):
                    mask=sum(((v&l).bit_count()%2)<<j for j,v in enumerate(cols))
                    insert(basis,mask)
            if old!=len(basis):
                rows.append(dict(t=str(f),p=int(p),dim=dims,image=im,increment=len(basis)-old,disks=count))
            if 2*n-len(basis)-2==target:break
        if 2*n-len(basis)-2==target:break
    return dict(d=d,rankUpper=2*n-len(basis)-2,factors=list(map(str,S)),rows=rows)
if __name__=='__main__':
    for d in [0,-1,-2,-3,-6,-13,-26,-39,-78]:
        r=run(d);print(json.dumps(r,separators=(',',':')),flush=True)
