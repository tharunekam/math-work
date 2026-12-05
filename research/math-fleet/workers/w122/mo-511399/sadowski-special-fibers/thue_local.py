"""Primitive local fourth-power and conic-content tests for the quartic Thue equations."""
from math import gcd,comb,isqrt
from functools import reduce
from pathlib import Path
import json,sys,warnings
from sympy import Poly, symbols, factorint
from smith_sieve import roots as conic_roots
root=Path(__file__).resolve().parent
T=symbols('t')
def val(n,p):
    assert n
    e=0
    while n%p==0:n//=p;e+=1
    return e,n
def unitclass(u,p):
    return u%16 if p==2 else pow(u%p,(p-1)//gcd(4,p-1),p)
def evalpoly(cs,t,p):
    w=0
    for c in cs:w=(w*t+c)%p
    return w
def lift(cs,z,p):
    vals=list(reversed(cs));n=len(vals)
    return [p**i*sum(vals[j]*comb(j,i)*z**(j-i) for j in range(i,n)) for i in reversed(range(n))]
def split(cs,p):
    ws=[v%p for v in cs]
    nonzero=next(j for j,x in enumerate(ws) if x)
    if p<199:
        return {x for x in range(p) if evalpoly(ws,x,p)==0},None
    poly=Poly.from_list(ws[nonzero:],gens=T,modulus=p);c,fs=poly.factor_list()
    exps=[int(k) for f,k in fs];d=reduce(gcd,[4]+exps)
    zeros=set()
    for f,k in fs:
        if f.degree()==1:
            a,b=map(int,f.all_coeffs());zeros.add(-b*pow(a,-1,p)%p)
    return zeros,(int(c),d)
def admissible(R,M,p,requested):
    accepted=set()
    def node(F,mat,vf,vg,asked):
        v,_=val(reduce(gcd,F),p);vf+=v;F=[n//p**v for n in F]
        g,_=val(reduce(gcd,sum(mat,[])),p);vg+=g;mat=[[n//p**g for n in a] for a in mat]
        asked={r for r in asked if r[0]>=vf and r[1]>=vg and r not in accepted}
        if not asked:return
        rf,coset=split(F,p);rm=conic_roots(mat,p);exc=rf|rm
        fixed={v for v in asked if v[:2]==(vf,vg)}
        if fixed:
            if p<199:
                m=16 if p==2 else p
                ok={unitclass(evalpoly(F,i,m),p) for i in range(m) if i%p not in exc}
                accepted.update(r for r in fixed if r[2] in ok)
            else:
                c,d=coset
                # The unit image is contained in c times d-th powers. Character
                # values map onto fourth-power cosets; test membership there.
                j=gcd(d,p-1)
                power=gcd(4,p-1)//j
                accepted.update(r for r in fixed if pow(r[2],power,p)==pow(c%p,(p-1)//j,p))
        for z in exc:
            nxt={r for r in asked if r not in accepted and ((r[0]>vf)==(z in rf)) and ((r[1]>vg)==(z in rm))}
            if nxt:node(lift(F,z,p),[lift(f,z,p) for f in mat],vf,vg,nxt)
    node(R,M,0,0,set(requested))
    if set(requested)-accepted:node(lift(R[::-1],0,p),[lift(f[::-1],0,p) for f in M],0,0,set(requested)-accepted)
    return accepted
def run(r,places):
    R=r['quartic'];M=r['matrix'];co=r['content'];a,b=[r['coefficients'][i] for i in r['pair']];delta=b-a
    assert r['gcd_bound'] in [1,2,3,6]
    ns=r['remaining_rhs'];vv={}
    for n in ns:
        g2,rem=divmod(n*co,delta);assert not rem and isqrt(g2)**2==g2
        vv[n]=isqrt(g2)
    stages=[]
    for p in sorted(set(places)|set(factorint(r['H']*abs(co)*delta))):
        targets={n:(val(n,p)[0],val(vv[n],p)[0],unitclass(val(n,p)[1],p)) for n in ns}
        ok=admissible(R,M,p,set(targets.values()))
        ns=[n for n in ns if targets[n] in ok];stages.append([p,len(ns)])
        if not ns:break
    return dict(id=r['id'],squarefree=r['squarefree'],initial=len(r['remaining_rhs']),stages=stages,remaining=ns)
if __name__=='__main__':
    warnings.filterwarnings('ignore')
    places=next(r['primes'] for r in map(json.loads,(root/'seed-ranks.jsonl').read_text().splitlines()) if r['t']==9932)
    rows=list(map(json.loads,(root/'fiber-thue-9932.jsonl').read_text().splitlines()))
    with (root/'thue-local-9932.jsonl').open('w') as f:
        for r in rows:
            z=run(r,places);print(json.dumps(z,separators=(',',':')),file=f,flush=True)
            print(z['id'],z['initial'],len(z['remaining']),flush=True)
