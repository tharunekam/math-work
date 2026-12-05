"""Prove all-height impossibility via explicit ideal powers and certified local unit saturation."""
from pathlib import Path
from math import gcd,prod
from sympy import primerange
import json,sys
from compact_ideals import read,chi,power,qp,factor
from orbit_sieve import periodic,eliminate
root=Path(__file__).resolve().parent
def run(t,D,classes):
    data=read(D);k=data.k;A=[1,12*t+7,12*t*t+19*t+8];a,b=A[:2];h=2*a*b;g=a+b
    assert k==b-a and len(data.roots)-1==prod(2*e+1 for p,e in factor(k).items() if chi(D,p)==1)
    cls=next(q['classes'] for q in json.loads((root/'integral-classes.json').read_bytes()) if q['t']==t)
    ds={j:cls[j]['squarefree'] for j in classes}
    for j in ds:
        w=a*b*ds[j][2];from math import isqrt
        assert w%D==0 and isqrt(w//D)**2==w//D
    tables={};resolved={};used_primes=set();sat={}
    for j in ds:
        for i in range(1,len(data.expr)):
            if data.nsign[i]<0:resolved[j,i]=['negative norm',data.powers[i]]
            else:tables[j,i]=[]
    for p in map(int,primerange(3,1700)):
        if D%p==0 or h%p==0:continue
        G=p-chi(D,p);active={i for (j,i) in tables if (j,i) not in resolved}
        if not active:break
        lookup=dict(zip([0,*sorted(active)],data.residues(p,[0,*sorted(active)])))
        unit=lookup[0];assert power(unit,G,D,p)==(1,0)
        for ji,calls in tables.items():
            if ji in resolved:continue
            j,i=ji;r=data.powers[i];u,v=lookup[i]
            if r>1:
                if k%p==0 or (q:=gcd(r,G))==1:continue
                normal=pow(pow(k,r,p),-1,p);w=(u*normal%p,v*normal%p)
                if power(unit,G//q,D,p)==(1,0) and power(w,G//q,D,p)!=(1,0):
                    resolved[ji]=['nonprincipal',p,G,q];used_primes.add(p)
                continue
            obs=periodic(A,ds[j],h,g,D,*unit,u,v,p);assert obs is not None
            calls.append((p,*obs))
            if not obs[1]:
                resolved[ji]=['empty orbit',p,obs[0]];used_primes.add(p)
            elif p in (47,97,193,397,797,1699):
                proof=eliminate(calls)
                if proof:
                    ps,L=proof;resolved[ji]=['combined orbits',L,[[pi,order,rs] for pi,order,rs in calls if pi in ps]];used_primes.update(ps)
    need=sorted({q for p in used_primes for q in factor(p-chi(D,p))})
    cache={}
    for q in need:
        for p in map(int,primerange(3,200000)):
            if not D%p:continue
            n=p-chi(D,p)
            if n%q:continue
            if p not in cache:cache[p]=data.residues(p,[0])[0]
            u=cache[p]
            if power(u,n//q,D,p)!=(1,0):
                sat[q]=[p,list(u),n];break
        else:raise ValueError(('unit saturation failed',q))
    for j in ds:
        results=[[i,resolved[j,i]] for i in range(1,len(data.expr)) if (j,i) in resolved];remaining=[i for i in range(1,len(data.expr)) if (j,i) not in resolved]
        out=dict(t=t,abc=A,class_id=j,squarefree=ds[j],D=D,expected_ideals=len(data.roots)-1,ideal_powers=data.powers[1:],proof=results,missing=remaining,saturation=sat)
        (root/f'compact-obstruction-{t}-{j}.json').write_text(json.dumps(out,separators=(',',':'))+'\n');print('COMPACT',t,j,len(results),'missing',remaining,'saturation',need,flush=True)
if __name__=='__main__':run(int(sys.argv[1]),int(sys.argv[2]),list(map(int,sys.argv[3:])))
