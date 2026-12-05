"""Identify every surviving stream by primitive norm congruence, then bound its exponent."""
from pathlib import Path
from math import prod,gcd,isqrt
from itertools import combinations
import json,sys
from stream_unit import stream_unit
from exponent_sieve import run as lift
from replay_exponents import verify
root=Path(__file__).resolve().parent
def start_bound(abc):
    roots=[i*j for i,j in combinations(abc,2)];B=sum(roots);C=sum(p*q for p,q in combinations(roots,2))
    disc=9**6*prod((p-q)**2 for p,q in combinations(roots,2));A=81*C-27*B*B
    ell=lambda n:3*len(str(n))
    c=11*(isqrt(disc)+1)*(8+ell(disc))**4;e=10**4*max(16*A*A,256*disc)
    return 5*10**64*c*ell(c)*(c+ell(e))
def run(t,j,x):
    rec=json.loads((root/f'stream-class-{t}-{j}.json').read_bytes())
    D=rec['D'];abc=rec['abc'];ds=rec['squarefree'];a,b=[abc[i] for i in rec['pair']];k=b-a;h=2*a*b;g=a+b
    u=h*x+g;v=isqrt((u*u-k*k)//D);assert u*u-D*v*v==k*k and v>0
    d=gcd(u,v);M=(k//d)**2;z=((u//d)*pow(v//d,-1,M))%M
    remaining={tuple(row[:2]) for row in rec['surviving']};labels={(M,z),(M,-z%M)};assert remaining and remaining<=labels
    pd=rec['period'];m=rec['modulus'];unit_modulus=None
    if pd<=4000000:
        E,F,order=stream_unit(D,pd);assert order==pd
    else:
        from large_unit_residues import get
        first=get(D,h,pd,170000,0);second=get(D,h,pd,170000,1)
        assert first==second;unit_modulus,E,F=first;assert unit_modulus%m==0
    assert (E%m,F%m)==(rec['E'],rec['F'])
    cut=start_bound(abc)+1000;goal=10**(len(str(cut))+3)
    certfile=root/f'anchored-exponents-{t}-{j}.json'
    out=json.loads(certfile.read_bytes()) if certfile.exists() and certfile.stat().st_size else lift(abc,ds,D,E,F,u,v,h,g,goal,certfile.name)
    mod,res=verify(out,abc,ds,(D,E,F,a,b),(u,v),unit_modulus,pd);assert 2*cut<mod
    signed={a for r in res for a in (r,r-mod) if -cut<a<cut}
    assert signed=={0},sorted(signed)
    marks={tuple(y) for y in rec['finite_marks']}
    if x>0:
        terms=[1+a*x for a in abc];y=isqrt(prod(terms))
        if all(w%f==0 and isqrt(w//f)**2==w//f for w,f in zip(terms,ds)):
            assert y*y==prod(terms);marks.add((x,y))
    out=dict(t=t,class_id=j,abc=abc,squarefree=ds,period=pd,streams=rec['streams'],exclusions=len(rec['obstructions']),surviving_labels=sorted(remaining),anchor=x,anchor_norm=[u,v],exponent_bound=cut,modulus=mod,residues=res,possible_exponents=sorted(signed),marks=sorted(marks))
    (root/f'anchored-complete-{t}-{j}.json').write_text(json.dumps(out,separators=(',',':'))+'\n');print('GLOBAL',t,j,sorted(marks),flush=True)
if __name__=='__main__':run(*map(int,sys.argv[1:]))
