"""Independently replay ideal exclusions without choosing a generator of the finite torus."""
from functools import lru_cache
from math import gcd,isqrt,prod
from itertools import product as cartesian
from types import SimpleNamespace
import json,sys
from sympy import isprime
from compact_ideals import factor
from check_compact import Checker,power,product as mul
from split_basis import Basis,root
from replay_exponents import verify
from anchored_streams import start_bound
def run(t,j):
    rec=json.loads((root/f'split-obstruction-{t}-{j}.json').read_bytes());A=rec['abc'];ds=rec['squarefree'];D=rec['D']
    a,b=A[:2];h=2*a*b;g=a+b;k=b-a;data=Basis(D);R=data.R
    C=Checker(SimpleNamespace(D=D,k=k,factors=data.factors,expr=data.terms,sgn=data.sign))
    def sat(witnesses,places):
        needed=set()
        for p in places:needed.update(factor(p-(1 if C.base(p) else -1)))
        assert needed==set(map(int,witnesses))
        for l,(v,n,z) in witnesses.items():
            l=int(l);u=C.elt(v,0)
            assert isprime(l) and list(u)==z and n==v-(1 if C.base(v) else -1) and n%l==0 and power(u,n//l,D,v)!=(1,0)
    @lru_cache(maxsize=700)
    def prep(p):
        assert isprime(p) and (D*k*h)%p
        square={}
        for v in range(p):square.setdefault(v*v%p,[]).append(v)
        forms=[{q*z%p for z in square} for q in ds]
        allowed=set();npoints=0
        for u in range(p):
            vv=square.get((u*u-1)*pow(D,-1,p)%p,[])
            npoints+=len(vv);x=(k*u-g)*pow(h,-1,p)%p
            if all((1+c*x)%p in s for c,s in zip(A,forms)):
                allowed.update(power((u,v),R,D,p) for v in vv)
        G=p-(1 if C.base(p) else -1);assert npoints==G
        unit=C.elt(p,0);bases=[]
        for i,(q,r) in enumerate(zip(data.primes,data.powers)):
            a0,b0=C.elt(p,i+1);den=pow(q,-r,p)
            bases.append(power((a0*den%p,b0*den%p),R//r,D,p))
        return allowed,unit,bases,G
    @lru_cache(maxsize=7000)
    def filter_orbit(p,start):
        allowed,unit,_,G=prep(p);v=start;res=[]
        for i in range(G):
            if v in allowed:res.append(i)
            v=mul(v,unit,D,p)
            if v==start:return i+1,res
        raise ArithmeticError('norm-one period failure')
    labelset=set(data.labels);used=set()
    for lab,L,ps in rec['proof']:
        m=tuple(lab);assert m in labelset;labelset.remove(m);live=None
        for p in ps:
            used.add(p);_,_,bases,G=prep(p);v=(1,0)
            for z,n in zip(bases,m,strict=True):v=mul(v,power(z,n%G,D,p),D,p)
            order,rs=filter_orbit(p,v)
            if not rs:live=0;break
            assert L%order==0;mask=sum(1<<r for r in rs);width=order
            while width<L:mask|=mask<<width;width*=2
            mask&=(1<<L)-1;live=mask if live is None else live&mask
        assert live==0
    assert sorted(labelset)==list(map(tuple,rec['surviving'])) and len(data.labels)==rec['labels']
    sat(rec['saturation'],used);marks=[]
    if labelset:
        mark=json.loads((root/f'split-anchor-{t}-{j}.json').read_bytes());x=mark['x'];u,v=mark['anchor']
        assert u==h*x+g and u*u-D*v*v==k*k and v>=0 and mark['cut']==start_bound(A)+1000
        anchor_vals=[]
        for p,side in zip(data.primes,data.side):
            rr=C.base(p);depth=2*factor(k)[p]+2;mod=p
            while mod<p**depth:mod*=mod;rr=(rr-(rr*rr-D)*pow(2*rr,-1,mod))%mod
            n=u+v*(rr if side==0 else -rr);val=0
            while n%p==0:val+=1;n//=p
            anchor_vals.append(val-factor(k)[p])
        assert anchor_vals==mark['ideal'] and labelset=={tuple(anchor_vals),tuple(-z for z in anchor_vals)}
        cert=json.loads((root/f'split-lift-{t}-{j}.json').read_bytes());used=set(cert['initial'][2])
        used.update(p for _,ps,_,_ in cert['steps'] for p in ps)
        sat(mark['saturation'],used);assert sorted(used)==mark['lifting_primes']
        B,rs=verify(cert,A,ds,(D,None,None,a,b),(u,v),unit_provider=lambda p:C.elt(p,0))
        assert set(factor(B))<=set(map(int,mark['saturation']))
        assert B==mark['B'] and rs==mark['rs'] and 0 in rs and all(gcd(B,r)>mark['cut'] for r in rs)
        vals=[1+c*x for c in A];assert all(w%f==0 and isqrt(w//f)**2==w//f for w,f in zip(vals,ds))
        y=isqrt(prod(vals));assert y*y==prod(vals);marks.append([x,y])
    res=dict(t=t,class_id=j,D=D,ideal_labels=len(data.labels),excluded=len(rec['proof']),surviving=sorted(labelset),marks=marks)
    (root/f'split-replay-{t}-{j}.json').write_text(json.dumps(res,separators=(',',':'))+'\n')
    print('CHECKED',j,len(data.labels),marks,flush=True)
if __name__=='__main__':run(*map(int,sys.argv[1:]))
