"""Close the final reflected squareclass and transport the two positive inputs."""
from pathlib import Path
from math import prod,isqrt
from itertools import product
from sympy import primerange
import json
from verify_orbit_sieve import replay
from integral_classes import necessary
from pell_fibers import factors,squarefree_choices
from flint import fmpz
root=Path(__file__).resolve().parent
def run():
    t=20997716
    s=next(v for v in map(json.loads,(root/'seed-ranks.jsonl').read_text().splitlines()) if v['t']==t)
    b=12*t+7;c=12*t*t+19*t+8;abc=[c-b,c-1,c]
    r=json.loads((root/f'reflected-family-{t}.json').read_bytes())
    ds=[(u*v,u,v) for u,v in product(squarefree_choices(factors(b-1)),squarefree_choices(factors(b)))]
    assert len(ds)==r['initial_classes']
    for p,k in r['sieve']:
        ds=[d for d in ds if necessary(p,abc,d)];assert len(ds)==k
    assert list(map(list,ds))==r['surviving']==[[1,1,1],[371641,371641,1]]
    cert=json.loads((root/f'orbit-fiber-reflected-{t}-0.json').read_bytes())
    assert cert['abc']==abc and cert['squarefree']==r['unresolved'][0] and replay(cert)
    known=json.loads((root/f'pell-projection-reflected-{t}-class-0-1000.json').read_bytes());assert known['squarefree_parts']==[1,1,1]
    assert r['completed']==[[1,1,1]] and r['confirmed']==[16*c-8] and len(known['marks'])==1
    z,y=known['marks'][0];assert z==16*c-8 and y*y==prod(1+z*h for h in abc)
    K=1+c*t;inputs=[t,t+K*z];original=[1,b,c];roots=[int(fmpz(prod(1+x*h for h in original)).isqrt()) for x in inputs];assert all(v*v==prod(1+x*h for h in original) for x,v in zip(inputs,roots))
    out=dict(parameter=t,original=original,modulus=K,residue=t,all_positive_in_residue=list(zip(inputs,roots)),reflected=abc,all_positive_on_reflected=known['marks'],local_classes=r['surviving'],excluded=cert['squarefree'],orbit_cycles=[x[2][0][:2] for x in cert['proof']]);(root/'last-progression-complete.json').write_text(json.dumps(out,separators=(',',':'))+'\n');print(json.dumps(out),flush=True)
if __name__=='__main__':run()
