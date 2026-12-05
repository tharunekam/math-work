"""Force prime divisors of the relative shift for the five A-orbit transfer tests."""
from pathlib import Path
import json
import argparse
import numpy as np
from cross import K,primes,orbit,local_values
ROOT=Path(__file__).resolve().parent

def check(q,bound,base_primes):
    L=K*q
    ps=sorted(set(primes(L,bound))-base_primes)
    tables=[]
    for p in ps:
        t,xx=orbit(p,0,L)
        z=np.arange(p,dtype=np.int64);qr=np.zeros(p,dtype=bool);qr[(z*z)%p]=True
        tables.append((p,qr,t,xx))
    candidates=[]
    for s in range(5):
        # Split by relative class n, so working memory is at most one vector of length L.
        survivors=0;details=[];used=set()
        for n in range(1,q):
            j=np.arange(L,dtype=np.int32)
            for p,qr,t,xx in tables:
                if not len(j):break
                k=(j+K*n)%len(t)
                val=local_values(t[j%len(t)],xx[s,k],p)
                old=len(j);j=j[qr[val]]
                if len(j)!=old:used.add(p)
            survivors+=len(j)
            if len(j):details.append([n,len(j)])
        candidates.append(dict(section=s,additional_nonzero_residues=survivors,
                               nonempty_relative_classes=details,primes_with_eliminations=sorted(used)))
    return dict(q=q,common_period=L,prime_bound=bound,rows=candidates)


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('q',nargs='+',type=int)
    parser.add_argument('--prime-bound',type=int,default=150000)
    parser.add_argument('--output',default='diagonal-lifts.json')
    args=parser.parse_args()
    out=[]
    base=set(primes(K,args.prime_bound))
    for q in args.q:
        r=check(q,args.prime_bound,base);out.append(r)
        print(q,[g['additional_nonzero_residues'] for g in r['rows']],flush=True)
        (ROOT/args.output).write_text(json.dumps(out,separators=(',',':'))+'\n')
