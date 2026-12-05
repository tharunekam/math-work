"""Verify a Cassels pairing on the locally soluble double covers of a split cubic."""
from fractions import Fraction as Q
from itertools import product
from math import gcd,isqrt,lcm,prod
from pathlib import Path
import json
from sympy import factorint,symbols,sqrt_mod
from sympy.solvers.diophantine.diophantine import diop_ternary_quadratic
from rank_bounds import vp,symbol
x,y,z=symbols('x y z',integer=True)

def tangent_points(e,d):
    sol=[];lines=[]
    for i in range(3):
        j=(i+1)%3;k=(i+2)%3;A=e[j]-e[k];B=d[j];C=-d[k]
        q=diop_ternary_quadratic(A*x*x+B*y*y+C*z*z)
        if q is None or any(t is None for t in q):return None
        u,v,w=map(int,q)
        if not (u or v or w) or A*u*u+B*v*v+C*w*w:return None
        sol.append([u,v,w]);L=[A*u,0,0,0];L[j+1]=B*v;L[k+1]=C*w
        g=gcd(*L);lines.append([v//g for v in L])
    return sol,lines

def sproot(n,p,N):
    vs,v=vp(n,p);assert vs%2==0 and symbol(n,p)==0;m=p**N
    if p==2:
        a=1
        for k in range(3,N):
            if (a*a-v)%(2**(k+1)):a+=2**(k-1)
    else:
        a=int(sqrt_mod(v%p,p));k=1
        while k<N:
            k=min(k*2,N);m1=p**k;a=(a-(a*a-v)*pow(2*a,-1,m1))%m1
    assert (a*a-v)%m==0
    return (p**(vs//2)*a)%m

def hilbert(a,b,p):
    k,u=vp(a,p);j,v=vp(b,p)
    if p!=2:return ((p-1)//2*k*j + (symbol(u,p)//2)*j+(symbol(v,p)//2)*k)%2
    return (((u-1)//2)*((v-1)//2)+k*((v*v-1)//8)+j*((u*u-1)//8))%2

def local_witness(e,d,target,L,p):
    M=lcm(*map(abs,d));vmax=max(vp(abs(r-s),p)[0] for r in e for s in e if r!=s)
    def samples():
        if p==2:
            for n in range(1,32,2):yield n,2
        for k in range(vmax+5):
            for r in e:
                for u in range(1,100):
                    for sign in [1,-1]:yield r+sign*u*p**k,1
    for n,q in samples():
        Ns=[(n-r*q*q)*M*M//w for r,w in zip(e,d)]
        if not all(Ns) or any(symbol(v,p)!=0 for v in Ns):continue
        for N in (10,18,32):
            m=p**N;vs=[sproot(v,p,N) for v in Ns]
            for signs in product([1,-1],repeat=3):
                P=[q*M]+[(s*r)%m for s,r in zip(signs,vs)]
                U=[sum(a*b for a,b in zip(line,P))%m for line in L]
                if any(u==0 or vp(u,p)[0]+(3 if p==2 else 1)>N for u in U):continue
                k=[hilbert(u,b,p) for u,b in zip(U,target)]
                return dict(p=p,n=n,q=q,scale=M,precision=N,local_point=P,tangents=U,bits=k)
    raise ValueError(('no local witness',e,d,p))

def main():
    rows=json.load(open('selmer-cover-cases.json'));allout=[]
    for abc in [(1,571,27409),(1,1824,269953)]:
        a,b,c=abc;e=(-a*b,-a*c,-b*c);by={}
        for key,k,d in rows:
            if tuple(key)==abc:by.setdefault(k,[]).append(d)
        target=min((ds for ds in by[2] if min(ds)>0),key=lambda t:max(t))
        done=False
        for d in sorted(by[1],key=lambda t:max(map(abs,t))):
            tang=tangent_points(e,d)
            if not tang:continue
            pset=sorted({2}|set(factorint(abs(prod(e[j]-e[(j+1)%3] for j in range(3)))*prod(map(abs,d))*prod(target))))
            sol,L=tang
            try:local=[local_witness(e,d,target,L,p) for p in pset]
            except ValueError:continue
            result=sum(sum(v['bits']) for v in local)%2
            out=dict(abc=abc,classes=[d,target],conic_points=sol,lines=L,local=local,global_bit=result)
            print(abc,d,target,'bits',[(r['p'],sum(r['bits'])%2) for r in local],'global',result,flush=True)
            allout.append(out);done=True;break
        assert done
    Path('cassels-receipts.json').write_text(json.dumps(allout,indent=2)+'\n')
if __name__=='__main__':main()
