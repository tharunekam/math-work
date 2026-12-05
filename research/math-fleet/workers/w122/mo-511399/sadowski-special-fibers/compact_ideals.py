"""Verify factored quadratic algebraic integers, their principal ideals and finite residues."""
from pathlib import Path
from functools import lru_cache
from collections import Counter
from math import prod,gcd,isqrt
from sympy import factorint,sqrt_mod,isprime
import gzip,base64,json,sys
root=Path(__file__).resolve().parent
@lru_cache(maxsize=10000)
def factor(n):
    f={int(p):int(e) for p,e in factorint(n).items()};assert prod(p**e for p,e in f.items())==n and all(isprime(p) for p in f)
    return f
def val(n,p):
    assert n
    k=0
    while n%p==0:n//=p;k+=1
    return k
def signreal(a,b,D):
    if a<0 and b<0:return -1
    if a>=0 and b>=0:return 1
    return (1 if a>=0 else -1) if a*a>D*b*b else (1 if b>=0 else -1)
def chi(d,p):
    if p==2:return 0
    z=pow(d%p,(p-1)//2,p);return 1 if z==1 else -1 if z else 0
def vroot(d,p,r,n):
    power=p
    while power<p**n:
        inc=((d-r*r)//power*pow(2*r,-1,p))%p
        r+=power*inc;power*=p
    assert (r*r-d)%power==0;return r
@lru_cache(maxsize=12000)
def base_root(D,p):
    x=int(sqrt_mod(D,p));assert x and (x*x-D)%p==0
    return min(x,p-x)
def local_factor(D,p,a,b,q):
    # The returned unit has norm nonzero modulo p after removing its local valuation.
    typ=chi(D,p);N=a*a-D*b*b;vn=val(N,p);vq=val(q,p)
    if not typ:return (vn-2*vq,),()
    iq=pow((q//p**vq)%p,-1,p)
    if typ<0:
        v=vn//2;assert 2*v==vn and a%p**v==0 and b%p**v==0
        return (v-vq,),((a//p**v)*iq%p,(b//p**v)*iq%p)
    h=vroot(D,p,base_root(D,p),vn+1);v=[];u=[]
    for r in (h,-h):
        f=a+b*r;assert f and f%p**(vn+1)
        w=val(f,p);v.append(w-vq);u.append(f//p**w*iq%p)
    assert sum(v)==vn-2*vq
    return tuple(v),tuple(u)
def qp(x,y,D,p):
    return ((x[0]*y[0]+D*x[1]*y[1])%p,(x[0]*y[1]+x[1]*y[0])%p)
def power(x,n,D,p):
    w=(1,0)
    while n:
        if n%2:w=qp(w,x,D,p)
        x=qp(x,x,D,p);n//=2
    return w
class Data:
    def __init__(self,D,k,factors,expr,powers=None):
        self.D=D;self.k=k;self.factors=factors;self.expr=expr;self.powers=powers or [0]+[1]*(len(expr)-1)
        assert D%4==3 and prod(factor(D))==D
        self.valuations=[];self.sign=[];self.normsign=[]
        for a,b,q in factors:
            assert q>0 and gcd(gcd(abs(a),abs(b)),q)==1
            n=a*a-D*b*b;self.normsign.append(1 if n>0 else -1);self.sign.append(signreal(a,b,D))
            primes=set(factor(abs(n)))|set(factor(q));v={}
            for p in primes:
                vv,_=local_factor(D,p,a,b,q)
                v.update({(p,i):z for i,z in enumerate(vv) if z})
            self.valuations.append(v)
        self.ideals=[];self.sgn=[];self.nsign=[];self.roots=[]
        for j,terms in enumerate(expr):
            v=Counter();sg=ns=1
            for i,e in terms:
                if e%2:sg*=self.sign[i];ns*=self.normsign[i]
                for key,n in self.valuations[i].items():v[key]+=n*e
            v={k:z for k,z in sorted(v.items()) if z}
            assert (j or ns==1) and all(n>0 and n%self.powers[j]==0 for n in v.values()) and prod(p**(z*(2 if chi(D,p)<0 else 1)) for (p,i),z in v.items())==k**(2*self.powers[j]),(j,v)
            self.sgn.append(sg);self.ideals.append(v);self.nsign.append(ns)
            self.roots.append({key:z//self.powers[j] for key,z in v.items()} if j else {})
        assert len(set(tuple(v.items()) for v in self.roots[1:]))==len(self.ideals)-1
    def residues(self,p,selection):
        D=self.D;typ=chi(D,p);assert typ
        data=[local_factor(D,p,a,b,q) for a,b,q in self.factors];out=[]
        for i in selection:
            sg=self.sgn[i];terms=self.expr[i];ideal=self.ideals[i]
            if typ==1:
                z=[sg,sg]
                for j,e in terms:
                    for c in (0,1):z[c]=z[c]*pow(data[j][1][c],e%(p-1),p)%p
                for c in (0,1):
                    if ideal.get((p,c),0):z[c]=0
                a=(z[0]+z[1])*pow(2,-1,p)%p;b=(z[0]-z[1])*pow(2*base_root(D,p),-1,p)%p
            elif ideal.get((p,0),0):a,b=0,0
            else:
                v=(sg,0)
                for j,e in terms:v=qp(v,power(data[j][1],e%(p*p-1),D,p),D,p)
                a,b=v
            assert (a*a-D*b*b-(self.nsign[i]*pow(self.k,2*self.powers[i],p)))%p==0
            out.append((a,b))
        return out
def read(D):
    f=root/f'ideal-powers-{D}.json.gz.b64'
    if not f.exists():f=root/f'compact-candidates-{D}.json.gz.b64'
    v=json.loads(gzip.decompress(base64.b64decode(f.read_bytes())));assert v[0]==D
    return Data(*v)
if __name__=='__main__':
    for D in map(int,sys.argv[1:]):
        d=read(D);n=prod(2*e+1 for p,e in factor(d.k).items() if chi(D,p)==1)
        print('IDEALS',D,len(d.ideals)-1,n,'MAXPRIME',max(p for v in d.valuations for p,i in v),'TEST',d.residues(47,[0,1]),flush=True)
