"""Search all ordered distinct receiving/donating positive fibers with indices 0..L."""
import argparse
import json
from pathlib import Path
from math import isqrt
import numpy as np
from sympy import primerange
from cross import SEEDS,K,step,sections
from trace import point

ROOT=Path(__file__).resolve().parent


def tables():
    small=[]
    for q in primerange(5,2200):
        if q==11:continue
        p=int(q)
        states=[]
        for seed in SEEDS:
            t,s=seed[0]%p,seed[1]%p
            initial=(t,s);tv=[];sv=[]
            for _ in range(2*p+3):
                tv.append(t);sv.append(s)
                a,b=step(t,s);t,s=a%p,b%p
                if (t,s)==initial:break
            assert (t,s)==initial
            ts=np.array(tv,dtype=np.int64);ss=np.array(sv,dtype=np.int64)
            sec=np.stack([ts,(4*ts+1)%p,((21*ts+13-3*ss)*((p+1)//2))%p,
                          ((21*ts+13+3*ss)*((p+1)//2))%p,
                          ((16*ts*ts+20*ts+5)%p)*((((144*ts+276)%p)*ts%p*ts+157*ts+24)%p)%p])
            states.append(((12*ts+7)%p,(12*ts*ts+19*ts+8)%p,sec))
        h=len(states[0][0])
        if K%h==0:continue
        qr=np.zeros(p,dtype=bool);j=np.arange(p,dtype=np.int64);qr[j*j%p]=True
        small.append((p,qr,states))
    return small


def scan(limit,output):
    base=np.load(ROOT/'cross.npz')
    extra=tables()
    stats=[];results=[]
    for key in base:
        r,d,s=map(int,key)
        jbase,kbase=base[key]
        if r==d: all_cases=(limit+1)*limit
        else: all_cases=(limit+1)**2
        nontrivial=(r==d or (r,d,s) in ((0,1,2),(1,0,3)))
        after_first=0;direct=0
        for jb in range(0,limit+1,K):
            jj=jb+jbase
            for kb in range(0,limit+1,K):
                kk=kb+kbase
                keep=(jj<=limit)&(kk<=limit)
                if nontrivial:keep &= jj!=kk
                J,H=jj[keep],kk[keep]
                after_first+=len(J)
                for p,qr,states in extra:
                    if len(J)==0:break
                    b,c,_=states[r]
                    sec=states[d][2][s]
                    x=sec[H%len(sec)]
                    u=J%len(b)
                    val=((1+x)*((b[u]*x+1)%p)%p)*((c[u]*x+1)%p)%p
                    keep=qr[val]
                    J,H=J[keep],H[keep]
                for j,k in zip(J.tolist(),H.tolist()):
                    t,v=point(r,j);x=sections(*point(d,k))[s]
                    f=(x+1)*((12*t+7)*x+1)*((12*t*t+19*t+8)*x+1)
                    direct+=1
                    if isqrt(f)**2==f:
                        own=sections(t,v)
                        answer=dict(receiver=r,donor=d,section=s,j=j,k=k,known=(own.index(x) if x in own else -1))
                        results.append(answer)
                        if x not in own:
                            print('SIX',answer,flush=True)
                            (ROOT/'new-six.json').write_text(json.dumps(answer))
        stats.append(dict(receiver=r,donor=d,section=s,all_distinct_fiber_cases=all_cases,
                          after_first_sieve_excluding_proved_equalities=after_first,integer_sqrt_tests=direct))
    res=dict(last_index=limit,each_seed_indices=[0,limit],ordered_distinct_fiber_section_cases=sum(r['all_distinct_fiber_cases'] for r in stats),
             ruled_known_equalities=2*(limit+1),extra_primes=[p for p,_,_ in extra],rows=stats,hits_beyond_proved_equalities=results)
    (ROOT/output).write_text(json.dumps(res,indent=1)+'\n')
    print(res['ordered_distinct_fiber_section_cases'],'cases',sum(x['after_first_sieve_excluding_proved_equalities'] for x in stats),'after first',
          sum(x['integer_sqrt_tests'] for x in stats),'integer tests',len(results),'hits',flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('limit',type=int);p.add_argument('output')
    a=p.parse_args();scan(a.limit,a.output)
