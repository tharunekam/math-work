"""Conjugate the two surviving ideals to one anchor and isolate its true unit exponent."""
from functools import lru_cache
from math import gcd,isqrt
from pathlib import Path
import json,sys
from split_basis import Basis,root,saturation
from compact_ideals import local_factor,val,factor
from anchored_streams import start_bound
from exponent_sieve import run as lift
from replay_exponents import verify
def run(t,j,x):
    z=json.loads((root/f'split-obstruction-{t}-{j}.json').read_bytes());D=z['D'];data=Basis(D)
    A=z['abc'];ds=z['squarefree'];a,b=A[:2];k=b-a;h=2*a*b;g=a+b;u=h*x+g
    v=isqrt((u*u-k*k)//D);assert u*u-D*v*v==k*k
    m=[local_factor(D,p,u,v,1)[0][i]-val(k,p) for p,i in zip(data.primes,data.side,strict=True)]
    assert {tuple(n) for n in z['surviving']}=={tuple(m),tuple(-n for n in m)}
    assert all((1+a*x)%d==0 and isqrt((1+a*x)//d)**2==(1+a*x)//d for a,d in zip(A,ds))
    @lru_cache(maxsize=25000)
    def unit(p):return data.residues(p,True)[0]
    cut=start_bound(A)+1000;goal=10**(len(str(cut))+8)
    f=root/f'split-lift-{t}-{j}.json'
    r=json.loads(f.read_bytes()) if f.exists() and f.stat().st_size else lift(A,ds,D,None,None,u,v,h,g,goal,f.name,unit)
    B,rs=verify(r,A,ds,(D,None,None,a,b),(u,v),unit_provider=unit)
    divs=[gcd(B,r) for r in rs];print('DIVISORS',j,[len(str(n)) for n in divs],len(str(cut)),flush=True)
    assert all(d>cut for d in divs)
    used=set(r['initial'][2]);used.update(p for _,ps,_,_ in r['steps'] for p in ps)
    sat=saturation(data,used)
    assert set(factor(B))<=set(sat)
    out=dict(t=t,class_id=j,D=D,x=x,anchor=[u,v],ideal=m,cut=cut,saturation=sat,
        lifting_primes=sorted(used),B=B,rs=rs,divisors=divs,possible_true_exponents=[0])
    (root/f'split-anchor-{t}-{j}.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
    print('GLOBAL ANCHOR',t,j,x,len(used),len(sat),flush=True)
if __name__=='__main__':run(*map(int,sys.argv[1:]))
