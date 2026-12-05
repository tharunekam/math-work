"""Recompute exact local values by Hensel lifting, then replay the short obstruction witnesses."""
from functools import lru_cache
from math import gcd,isqrt,prod
from pathlib import Path
import json,sys
from compact_ideals import read,factor
from sympy import isprime
from replay_exponents import matrix_power,matrix_product
root=Path(__file__).resolve().parent
def vstrip(a,p):
    if not a:return None,0
    v=0
    while a%p==0:a//=p;v+=1
    return v,a
def product(v,w,D,p):return ((v[0]*w[0]+D*v[1]*w[1])%p,(v[1]*w[0]+v[0]*w[1])%p)
def power(v,n,D,p):
    r=matrix_power((v[0],D*v[1]%p,v[1],v[0]),n,p)
    return r[0],r[2]
class Checker:
    def __init__(self,data):
        self.data=data
    @lru_cache(maxsize=None)
    def base(self,p):
        assert isprime(p) and p!=2;D=self.data.D
        r=next((n for n in range(1,p//2+1) if n*n%p==D%p),None)
        assert D%p;return r
    @lru_cache(maxsize=None)
    def vals(self,p):
        D=self.data.D;r=self.base(p)
        if r is None:
            z=[]
            for a,b,q in self.data.factors:
                v=vstrip(gcd(a,b),p)[0];w,den=vstrip(q,p);d=pow(den,-1,p)
                z.append((v-w,(d*(a//p**v)%p,d*(b//p**v)%p)))
            return z
        depth=3+max(vstrip(a*a-D*b*b,p)[0] for a,b,q in self.data.factors);m=p
        while m<p**depth:
            m*=m;r=(r-(r*r-D)*pow(2*r,-1,m))%m
        res=[]
        for a,b,q in self.data.factors:
            w,den=vstrip(q,p);t=[]
            for rr in (r,-r):
                v,unit=vstrip(a+b*rr,p);assert v is not None and v<depth
                t.append((v-w,unit*pow(den,-1,p)%p))
            res.append(t)
        return res
    @lru_cache(maxsize=6000)
    def elt(self,p,i):
        d=self.data;r=self.base(p);t=self.vals(p);terms=d.expr[i];sg=d.sgn[i]
        if r is None:
            valuation=sum(t[j][0]*e for j,e in terms);assert valuation>=0
            if valuation:return 0,0
            v=(sg%p,0)
            for j,e in terms:v=product(v,power(t[j][1],e%(p*p-1),d.D,p),d.D,p)
            return v
        comp=[]
        for n in (0,1):
            valuation=sum(t[j][n][0]*e for j,e in terms);assert valuation>=0
            a=sg
            if valuation:a=0
            else:
                for j,e in terms:a=a*pow(t[j][n][1],e,p)%p
            comp.append(a)
        u,v=comp;return (u+v)*pow(2,-1,p)%p,(u-v)*pow(2*r,-1,p)%p
    def check(self,rec):
        d=self.data;D=d.D;k=d.k;A=rec['abc'];ds=rec['squarefree'];g=A[0]+A[1];h=2*A[0]*A[1]
        assert rec['missing']==[] and rec['ideal_powers']==d.powers[1:] and [i for i,row in rec['proof']]==list(range(1,len(d.expr)))
        sat={}
        for l,(p,v,n) in rec['saturation'].items():
            l=int(l);assert isprime(l) and n==p-(1 if self.base(p) else -1) and n%l==0
            unit=self.elt(p,0);assert list(unit)==v and power(unit,n//l,D,p)!=(1,0);sat[l]=p
        def prime(p):
            G=p-(1 if self.base(p) else -1);assert all(q in sat for q in factor(G));return G
        def residues(i,p,ord):
            assert h%p;prime(p);v=unit=self.elt(p,0);v=self.elt(p,i);initial=v;out=[]
            square=[{f*y*y%p for y in range(p)} for f in ds]
            for n in range(ord):
                x=(v[0]-g)*pow(h,-1,p)%p
                if all((1+a*x)%p in s for a,s in zip(A,square)):out.append(n)
                v=product(v,unit,D,p)
            assert v==initial;return out
        for i,row in rec['proof']:
            typ=row[0]
            if typ=='negative norm':assert d.nsign[i]==-1 and D%4==3
            elif typ=='nonprincipal':
                p,G,q=row[1:];assert G==prime(p) and q==gcd(G,d.powers[i]);e=self.elt(p,0);w=self.elt(p,i);scalar=pow(k,-d.powers[i],p)
                assert power(e,G//q,D,p)==(1,0) and power((w[0]*scalar%p,w[1]*scalar%p),G//q,D,p)!=(1,0)
            elif typ=='empty orbit':
                assert d.powers[i]==1 and d.nsign[i]==1 and not residues(i,*row[1:])
            else:
                assert typ=='combined orbits' and d.powers[i]==1 and d.nsign[i]==1
                L,checks=row[1:];ls=list(range(L))
                for p,n,rr in checks:
                    assert L%n==0 and residues(i,p,n)==rr;rr=set(rr);ls=[x for x in ls if x%n in rr]
                assert not ls
        return len(rec['proof']),sorted(sat)
if __name__=='__main__':
    t=int(sys.argv[1]);D=int(sys.argv[2]);d=read(D);C=Checker(d)
    expected=prod((2*e+1 if C.base(p) else 1) for p,e in factor(d.k).items() if p!=2 and D%p)
    assert len(d.roots)-1==expected
    for j in map(int,sys.argv[3:]):
        rec=json.loads((root/f'compact-obstruction-{t}-{j}.json').read_bytes())
        n,s=C.check(rec);out=dict(class_id=j,t=t,D=D,all_ideals=n,saturation_primes=s)
        (root/f'compact-replay-{t}-{j}.json').write_text(json.dumps(out,separators=(',',':'))+'\n');print('VERIFIED',out,flush=True)
