#!/usr/bin/env python3
"""Replay a single dimension-44 nonfixed reciprocal pair; no field census."""
import json, math, runpy
from pathlib import Path
ff=runpy.run_path(str(Path(__file__).with_name('slope-nine-small.py')))
powf,base,tower,tr,AS=(ff[k] for k in ['power','base','tower','tr','AS'])

def run():
    m=22; q=2**m; M=q+1; N=q*q-1; k=5; g=M//k; s=g+1
    assert q>=256*k**4 and math.gcd(s,M)==1
    d=(q-2)+(q-1)*(((-s-(q-2))*pow(q-1,-1,M))%M)
    di=pow(d,-1,N)
    assert math.gcd(d,N)==1 and (d+1)%(q-1)==(d+s)%M==0
    assert math.gcd(d+1,N)==N//k and di not in {d,q*d%N}
    f,K=base(m)
    c0=next(1<<j for j in range(m) if tr(1<<j,m,K))
    L=tower(m,K,c0)
    z=next(z for i in range(1,100) if (z:=powf(q+i,N//k,L))!=1)
    assert powf(z,k,L)==1 and powf(z,q,L)==powf(z,k-1,L)
    c=1^z; ans=None
    for y in range(2,1000):
        t=K(y,y)^y; lam=1^L(c,t); invlam=powf(lam,N-1,L)
        a=AS(L(t,L(invlam,invlam)),2*m,L)
        if a is None:continue
        for x in [L(lam,a),L(lam,a)^lam]:
            if powf(x,d+1,L)!=1 or powf(x^1,d+1,L)!=z:continue
            ans=y,t,x;break
        if ans:break
    assert ans
    y,t,x=ans; xp=powf(x,q,L); b=powf(t,q-2,K)
    xs=[x,x^1,xp,xp^1,y,y^1]; bs=[powf(u,d,L)^powf(u^1,d,L) for u in xs]
    assert len(set(xs))==6 and bs==[b]*6
    ys=[L(powf(u,d,L),t) for u in xs]
    bis=[powf(u,di,L)^powf(u^1,di,L) for u in ys]
    assert len(set(ys))==6 and bis==[b]*6 and tr(t,m,K)==0
    return dict(m=m,degree=2*m,q=q,k=k,subgroup_order=N//k,slope=s,
      base_modulus=f,quadratic_tower_constant=c0,eta=z,t=t,output=b,
      d=d,six_inputs=xs,explicit_derivatives=bs,inverse_exponent=di,
      inverse_six_inputs=ys,inverse_explicit_derivatives=bis)

if __name__=='__main__':print(json.dumps(run(),indent=2))
