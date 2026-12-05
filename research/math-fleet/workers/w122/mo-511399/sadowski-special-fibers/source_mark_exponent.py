from indexed_norm import indexed_records
from exponent_sieve import run
from verify_orbit_sieve import replay
from replay_exponents import verify
from stream_unit import stream_unit
from math import isqrt,prod
from pathlib import Path
import json,sys
root=Path(__file__).resolve().parent
j,x=map(int,sys.argv[1:]);cfg=json.loads((root/f'indexed-class-100831-{j}.json').read_bytes())['result']
abc=cfg['abc'];ds=cfg['squarefree'];i,l=cfg['pair'];a,b=abc[i],abc[l];D=cfg['D'];E,F,pd=stream_unit(D,cfg['period']);h=2*a*b;g=a+b;k=b-a;u=h*x+g;v=isqrt((u*u-k*k)//D);assert u*u-D*v*v==k*k
live=replay(cfg,True,indexed_records);assert sorted(live)==[(u,-v),(u,v)]
name=f'exponent-source-100831-{j}-positive.json'
f=root/name
cert=json.loads(f.read_bytes()) if f.exists() and f.stat().st_size else run(abc,ds,D,E,F,u,v,h,g,10**201,name)
B,z=verify(cert,abc,ds,(D,E,F,a,b),(u,v))
first=json.loads((root/'class-100831-1-complete.json').read_bytes())
assert abc==first['abc'] and 2*(h+g)<10**24 and first['height_bound']+1000<10**201<B
cut=first['height_bound']+1000
assert 0 in z and all(min(n,B-n)>cut for n in z if n)
ys=[1+t*x for t in abc];y=isqrt(prod(ys));assert y*y==prod(ys) and all(w%d==0 and isqrt(w//d)**2==w//d for w,d in zip(ys,ds))
out=dict(t=100831,class_id=j,abc=abc,squarefree=ds,representatives=cfg['seeds'],surviving=cfg['surviving'],surviving_seeds=live,exponent_abs_less_than=cut,modulus=B,residues=z,point=[x,y],prime_checks=len(cert['initial'][2])+sum(len(s[1]) for s in cert['steps']))
(root/f'class-100831-{j}-complete.json').write_text(json.dumps(out,separators=(',',':'))+'\n');print('COMPLETE',out,flush=True)
