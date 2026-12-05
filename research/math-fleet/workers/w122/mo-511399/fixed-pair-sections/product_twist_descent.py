from fractions import Fraction as F
from itertools import combinations
from math import prod,lcm
import json
from sympy import Symbol,Poly,factor_list,factorint
from rank_bounds import local,symbol,insert

t=Symbol("t")
def run(a,b,u,v,du,dv):
    parameters=[a,b,u,v]
    twist=du*dv*(1+u*t)*(1+v*t)
    roots=[-a*b*twist,-a*t*twist,-b*t*twist]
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
    target=0
    for f in [F(0),F(1),F(-1),F(2),F(-2),F(3,2),F(-3,2),F(3),F(-3),F(4),F(-4),F(5),F(-5),F(1,2),F(-1,2),F(2,3),F(-2,3),F(1,3),F(-1,3)]:
        ew=[F(Poly(v,t).eval(f)) for v in roots]
        if len(set(ew))<3:continue
        vals=[F(v) if isinstance(v,int)else F(Poly(v,t).eval(f)) for v in S]
        if 0 in vals:continue
        e=[int(v*lcm(*(w.denominator for w in ew))**2)for v in ew]
        vs=[v.numerator*v.denominator for v in vals]
        # Deterministically enumerate all bad-prime residue disks at these modest primes.
        ps=sorted({2}|{p for v in vs if v for p in factorint(abs(v)) if p<5000})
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
    return dict(abcuv=parameters,classes=[du,dv],rankUpper=2*n-len(basis)-2,factors=list(map(str,S)),rows=rows)

def squarefree(n):
    return int(prod(p for p,e in factorint(n).items() if e%2))

def candidates(source):
    rows=json.load(open(source))
    seen=set()
    for row in rows:
        curves=list(map(int,row['abc']))
        marks=list(map(int,row['marks']))
        for a,b in combinations(curves,2):
            for u,v in combinations(marks,2):
                if (a,b,u,v) in seen: continue
                seen.add((a,b,u,v))
                du=squarefree((1+a*u)*(1+b*u))
                dv=squarefree((1+a*v)*(1+b*v))
                yield a,b,u,v,du,dv

if __name__=='__main__':
    import argparse
    p=argparse.ArgumentParser()
    p.add_argument('source')
    p.add_argument('start',type=int)
    p.add_argument('stop',type=int)
    args=p.parse_args()
    for args0 in list(candidates(args.source))[args.start:args.stop]:
        print(json.dumps(run(*args0),separators=(',',':')),flush=True)
