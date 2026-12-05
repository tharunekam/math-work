"""Independently check the recorded factorization, Selmer and Pell data on large Pell parameters."""
from pathlib import Path
from math import prod,isqrt
from functools import lru_cache
import json,subprocess,sys
import higher_descent as hd
from integral_classes import solve
from special_fiber_rank import gp
from pell_fibers import records
root=Path(__file__).resolve().parent

def run(seed,index):
    t,s=seed,{4:27,47:274}[seed]
    for _ in range(index):t,s=1057*t+184*s+736,6072*t+1057*s+4232
    raw=json.loads((root/f'higher-descent-{seed}-{index}.json').read_bytes())
    assert (raw['t'],raw['s'])==(t,s) and s*s==33*t*t+46*t+17
    primes=raw['primes'];assert primes==sorted(set(primes)) and min(primes)>=2
    p=subprocess.run([str(gp),'-fq'],input=f'print(vector({len(primes)},i,isprime({primes}[i])));\n',text=True,capture_output=True,check=True)
    assert not p.stderr and json.loads(p.stdout)==[1]*len(primes)
    @lru_cache(maxsize=None)
    def known(n):
        work=n;f={}
        for prime in primes:
            while work%prime==0:f[prime]=f.get(prime,0)+1;work//=prime
        assert work==1 and prod(a**e for a,e in f.items())==n
        return f
    hd.factors=known
    rr=hd.descent(t,s);print('DESCENT',seed,index,rr['upper'],flush=True)
    rr['integral']=solve(rr);assert rr==raw
    print('LOCAL',seed,index,len(rr['integral']['classes']),flush=True)
    ref=json.loads((root/f'higher-projection-{seed}-{index}-700.json').read_bytes())
    if "--native" in sys.argv:
        from native_records import records as native
        hd.fast_records=native
    else:hd.fast_records=records
    v=hd.project([1,12*t+7,12*t*t+19*t+8],rr['integral']['classes'],700)
    assert json.loads(json.dumps(v['marks']))==ref['marks'] and v['candidates']==ref['candidates'] and len(v['marks'])==5
    assert all(x>0 and y*y==prod(1+a*x for a in v['abc']) for x,y in v['marks'])
    audit=dict(seed=seed,index=index,t=t,primes=len(primes),upper=rr['upper'],classes=len(rr['integral']['classes']),norm_candidates=v['candidates'],marks=ref['marks'])
    (root/f'higher-audit-{seed}-{index}.json').write_text(json.dumps(audit,separators=(',',':'))+'\n');print('VERIFIED',seed,index,v['candidates'],flush=True)
if __name__=='__main__':run(*map(int,sys.argv[1:3]))
