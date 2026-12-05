"""Screen B donors in the k=-1 column against every A receiver at larger periods."""
import argparse
from pathlib import Path
import json
import numpy as np
from cross import K,orbit,primes,local_values
ROOT=Path(__file__).resolve().parent


def check(q,bound,base):
    L=K*q;prep=[]
    for p in sorted(set(primes(L,bound))-base):
        t,_=orbit(p,0,L);_,xx=orbit(p,1,L)
        z=np.arange(p,dtype=np.int64);qr=np.zeros(p,dtype=bool);qr[z*z%p]=True
        prep.append((p,qr,t,xx))
    out=[]
    for section in (0,3,4):
        used=set();count=0
        for n in range(1,q):
            j=np.arange(L,dtype=np.int32)
            for p,qr,t,xx in prep:
                if not len(j):break
                x=xx[section,(K*n-1)%xx.shape[1]]
                ok=qr[local_values(t[j%len(t)],x,p)]
                if not np.all(ok):used.add(p)
                j=j[ok]
            count+=len(j)
        out.append(dict(section=section,additional_nonzero_residues=count,primes_with_eliminations=sorted(used)))
    return dict(q=q,common_period=L,prime_bound=bound,rows=out)


if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('q',type=int,nargs='+');a.add_argument('--prime-bound',type=int,default=150000)
    args=a.parse_args();out=[];base=set(primes(K,args.prime_bound))
    for q in args.q:
        row=check(q,args.prime_bound,base);out.append(row)
        print(q,[z['additional_nonzero_residues'] for z in row['rows']],flush=True)
        (ROOT/'column-lifts.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
