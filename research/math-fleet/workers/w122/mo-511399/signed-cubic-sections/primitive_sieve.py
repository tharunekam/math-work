"""Refine the orbit sieve with primitive integer-polynomial residuals at singular reductions."""
from pathlib import Path
from functools import lru_cache
from math import gcd,isqrt
from flint import nmod_poly
import json,sys
root=Path(__file__).resolve().parent
def read(f):return json.loads((root/f).read_bytes())
def polyeval(a,m,p):
    out=0
    for c in reversed(a):out=(out*m+c)%p
    return out
def coeffs(H,u,v,q):
    if gcd(v,q)==1:
        m=u*pow(v,-1,q)%q
        return [polyeval(a,m,q) for a in H]
    assert gcd(u,q)==1
    m=v*pow(u,-1,q)%q;n=max(len(a) for a in H)
    return [polyeval([0]*(n-len(a))+a[::-1],m,q) for a in H]
def has_root(H,u,v,p,q):
    cs=coeffs(H,u,v,q);g=q
    for x in cs:g=gcd(g,x)
    if g==q:return True
    cs=[(x//g)%(q//g) for x in cs]
    # A simple modular root lifts freely. Only multiple roots need a higher-power test.
    rem=q//g
    if rem==p:
        F=nmod_poly(cs,p)
        if F.degree()<0:return True
        if F.degree()<1:return False
        if F.degree()==1:return True
        X=nmod_poly([0,1],p)
        return (X.pow_mod(p,F)-X).gcd(F).degree()>0
    rs=[i for i in range(p) if polyeval(cs,i,p)==0]
    der=[i*cs[i] for i in range(1,len(cs))]
    if any(polyeval(der,i,p) for i in rs):return True
    step=p
    while rs and step<rem:
        rs=[r+k*step for r in rs for k in range(p) if polyeval(cs,r+k*step,step*p)==0];step*=p
    return bool(rs)
def prime(p):return p>=2 and all(p%i for i in range(2,isqrt(p)+1))
def order(q,L):
    a,b=1,0
    for e in range(1,L+1):
        a,b=(23*a+132*b)%q,(4*a+23*b)%q
        if b==0:return e
    return 0
def main(L=5040,maximum=3000):
    H=[row['residual'] for n in (5,6) for row in read(f'five-conic-residuals-{n}.json')]
    assert len(H)==128 and len(H[14])==2 and H[14][0]==[0] and len(H[14][1])==1
    src=read('pell-orbit-sieve.json');assert L%src['period']==0
    states=[[set(range(L)) if v=='all' else {i+k for i in v for k in range(0,L,src['period'])} for v in rows] for rows in src['residues']]
    for seed in states:seed[14].clear()
    period=src['seeds'];summary=[]
    for p in range(2,maximum+1):
        if not prime(p):continue
        q=p
        while q<=max(256,p):
            r=order(q,min(L,2*q+2))
            if r and L%r==0:
                before=sum(len(a) for row in states for a in row)
                reductions=[[[(c%q) for c in poly] for poly in h] for h in H]
                for seed,rows in zip(period,states):
                    u,v=seed;coords=[]
                    for k in range(r):
                        coords.append((u%q,v%q));u,v=(23*u+132*v)%q,(4*u+23*v)%q
                    for i,ss in enumerate(rows):
                        if not ss:continue
                        bad={k for k in {a%r for a in ss} if not has_root(reductions[i],*coords[k],p,q)}
                        if bad:rows[i]={a for a in ss if a%r not in bad}
                after=sum(len(a) for row in states for a in row)
                if after<before:summary.append([p,q,r,before,after]);print(summary[-1],flush=True)
            q*=p
    out=dict(period=L,prime_limit=maximum,seeds=period,removed_known_zero_row=14,steps=summary,residues=[[sorted(v) for v in a] for a in states])
    print('remaining',[(i,len(a)) for i,a in enumerate(states[1]) if a],flush=True)
    (root/f'primitive-sieve-{L}.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
if __name__=='__main__':main(*map(int,sys.argv[1:]))
