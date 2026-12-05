"""Look for sixth marks at nonzero offsets from each of the known five moving marks."""
import json
import math
from pathlib import Path
import numpy as np
from sieve import step,slopes

ROOT=Path(__file__).resolve().parent
K=2520
B=10000


def ordered(t,s):
    return [t,4*t+1,(21*t+13-3*s)//2,(21*t+13+3*s)//2,
            (16*t*t+20*t+5)*(144*t**3+276*t*t+157*t+24)]


def base_residues(t,s,p):
    inv2=(p+1)//2
    return [t,(4*t+1)%p,((21*t+13-3*s)*inv2)%p,((21*t+13+3*s)*inv2)%p,
            ((16*t*t+20*t+5)%p)*((144*t*t*t+276*t*t+157*t+24)%p)%p]


def main(seed):
    raw=json.loads((ROOT.parent/'sadowski-index'/f'seed-{seed}.json').read_text())
    full=(1<<K)-1
    families=[[full]*(2*B+1) for _ in range(5)]
    for row in raw['primes_and_prefix_survivor_counts']:
        p,period=row[:2]
        start=tuple(z%p for z in raw['seed'])
        t,s=start; tv=[];sv=[]
        for _ in range(period):
            tv.append(t);sv.append(s)
            a,b=step(t,s);t,s=a%p,b%p
        assert (t,s)==start and K%period==0
        ts=np.array(tv,dtype=np.int64); ss=np.array(sv,dtype=np.int64)
        bases=base_residues(ts,ss,p)
        b=(12*ts+7)%p;c=(12*ts*ts+19*ts+8)%p
        qr=np.zeros(p,dtype=bool)
        j=np.arange(p,dtype=np.int64);qr[(j*j)%p]=True
        copies=full//((1<<period)-1)
        for i,base in enumerate(bases):
            allowed=families[i]
            active=[a for a,v in enumerate(allowed) if v and a!=B]
            local={}
            for r in {(a-B)%p for a in active}:
                x=(base+r)%p
                f=((1+x)*(1+(x*b)%p)%p)*((1+(x*c)%p)%p)%p
                local[r]=int.from_bytes(np.packbits(qr[f],bitorder='little').tobytes(),'little')*copies
            for a in active: allowed[a]&=local[(a-B)%p]
    possible=[[ (a-B,mask) for a,mask in enumerate(allowed) if a!=B and mask]
              for allowed in families]
    t,s=raw['seed']
    hits=[]
    for k in range(128):
        z=ordered(t,s);known=set(z)
        b,c=slopes(t)[1:]
        for i,rows in enumerate(possible):
            for diff,mask in rows:
                if not ((mask>>(k%K))&1):continue
                x=z[i]+diff
                if x<=0:continue
                f=(x+1)*(b*x+1)*(c*x+1)
                if math.isqrt(f)**2==f:
                    hits.append((i,diff,k,x in known))
                    if x not in known:print('SIX',seed,k,t,x,known,flush=True)
        t,s=step(t,s)
    out={'seed':raw['seed'],'period':K,'max_abs_nonzero_offset':B,'prefix':128,
         'allowed':[[[diff,[k for k in range(K) if mask&(1<<k)]] for diff,mask in rows] for rows in possible],
         'hits':hits}
    (ROOT/f'near-{seed}.json').write_text(json.dumps(out,indent=1)+'\n')
    print(seed,[len(rows) for rows in possible],len(hits),sum(not row[-1] for row in hits))


if __name__=='__main__':
    main(4)
    main(47)
