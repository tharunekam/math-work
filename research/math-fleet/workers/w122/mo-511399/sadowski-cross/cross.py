"""Two-dimensional square sieve: receiver index j, donor index k, both modulo a common period."""
import argparse
import json
from pathlib import Path
import numpy as np
from sympy import primerange

SEEDS=((4,27),(47,274))
K=2520
ROOT=Path(__file__).resolve().parent


def step(t,s):
    return 1057*t+184*s+736,6072*t+1057*s+4232


def sections(t,s):
    return [t,4*t+1,(21*t+13-3*s)//2,(21*t+13+3*s)//2,
            (16*t*t+20*t+5)*(144*t**3+276*t*t+157*t+24)]


def orbit(p,seed,limit):
    t,s=SEEDS[seed]
    t,s=t%p,s%p
    start=(t,s)
    ts=[];ss=[]
    while len(ts)<limit:
        ts.append(t);ss.append(s)
        u,v=step(t,s);t,s=u%p,v%p
        if (t,s)==start:break
    assert (t,s)==start and limit%len(ts)==0
    t=np.array(ts,dtype=np.int64);s=np.array(ss,dtype=np.int64)
    i2=(p+1)//2
    sec=[t,(4*t+1)%p,((21*t+13-3*s)*i2)%p,((21*t+13+3*s)*i2)%p,
         ((16*t*t+20*t+5)%p)*(((144*t+276)%p*t%p*t+157*t+24)%p)%p]
    return t, np.stack(sec)


def primes(k,bound):
    pp=np.array(list(primerange(3,bound+1)),dtype=np.int64)
    a=np.ones_like(pp); b=np.zeros_like(pp)
    c=1057%pp;d=184%pp
    n=k
    while n:
        if n%2:a,b=(a*c+33*b*d)%pp,(a*d+b*c)%pp
        c,d=(c*c+33*d*d)%pp,2*c*d%pp
        n//=2
    return [int(z) for z in pp[(a==1)&(b==0)]]


def local_values(t,x,p):
    b=(12*t+7)%p; c=((12*t+19)%p*t+8)%p
    return ((1+x)*((x*b+1)%p)%p)*((1+x*c)%p)%p


def dense(p,states,K):
    # A row is an exact bitset of donor residues, independently for each recipient/section.
    pair=[orbit(p,s,K) for s in (0,1)]
    z=np.arange(p,dtype=np.int64)
    qr=np.zeros(p,dtype=bool);qr[(z*z)%p]=True
    for recv in (0,1):
        tv=pair[recv][0]
        for donor in (0,1):
            for sec,xx in enumerate(pair[donor][1]):
                masks=[]
                copies=((1<<K)-1)//((1<<len(xx))-1)
                for t in tv:
                    ok=qr[local_values(t,xx,p)]
                    masks.append(int.from_bytes(np.packbits(ok,bitorder='little').tobytes(),'little')*copies)
                current=states[recv,donor,sec]
                states[recv,donor,sec]=[mask & masks[j%len(masks)] for j,mask in enumerate(current)]


def sparse(p,states,K):
    pair=[orbit(p,s,K) for s in (0,1)]
    z=np.arange(p,dtype=np.int64)
    qr=np.zeros(p,dtype=bool);qr[(z*z)%p]=True
    for (recv,donor,sec),(jj,kk) in states.items():
        tv=pair[recv][0];xx=pair[donor][1][sec]
        ok=qr[local_values(tv[jj%len(tv)],xx[kk%len(xx)],p)]
        states[recv,donor,sec]=jj[ok],kk[ok]


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--prime-bound',type=int,default=200000)
    ap.add_argument('--output',default='cross.npz')
    args=ap.parse_args()
    ps=primes(K,args.prime_bound)
    small=[p for p in ps if p<=4000]
    # Include every earlier prime whose two seed states close, including ramified 3.
    if 3 not in small:small.insert(0,3)
    states={(r,d,s):[(1<<K)-1]*K for r in (0,1) for d in (0,1) for s in range(5)}
    for p in small:dense(p,states,K)
    for key,rr in states.items():
        jj=[];kk=[]
        for j,mask in enumerate(rr):
            while mask:
                bit=mask&-mask
                jj.append(j);kk.append(bit.bit_length()-1)
                mask-=bit
        states[key]=(np.array(jj,dtype=np.int32),np.array(kk,dtype=np.int32))
    print('small',len(small),sum(len(x[0]) for x in states.values()),flush=True)
    more=[p for p in ps if p>4000]
    for p in more:sparse(p,states,K)
    residual={''.join(map(str,key)):np.stack(val) for key,val in states.items()}
    np.savez_compressed(ROOT/args.output,**residual)
    log={'period':K,'primes':small+more,'bound':args.prime_bound,'rows':[]}
    for (r,d,s),(j,k) in states.items():
        diff=(k-j)%K
        counts=np.bincount(diff,minlength=K)
        anti=(k+j)%K
        log['rows'].append(dict(receiver=r,donor=d,section=s,pairs=len(j),
                                possible_d=int(np.count_nonzero(counts)),
                                same=int(np.sum(k==j)),sum_index_most_frequent=int(np.bincount(anti,minlength=K).argmax()),
                                max_sum_class=int(np.bincount(anti,minlength=K).max())))
    (ROOT/'cross-summary.json').write_text(json.dumps(log,indent=1)+'\n')
    print('total',len(small)+len(more),sum(len(v[0]) for v in states.values()),flush=True)
    for row in log['rows']:print(list(row.values()))

if __name__=='__main__':main()
