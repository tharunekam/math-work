"""Exact three-statistic certificates for diffusion of matched 1/3 pairs."""
from bisect import bisect_right
from collections import Counter
import gzip
import hashlib
import json
from math import comb, factorial, lcm, prod
from pathlib import Path
import sys

here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parents[0]/'structural'))
from transport import Dinic


def occupancy(n):
    r=2*n-2
    # T[b,l] counts assignments of b labeled balls to l labeled boxes with >=3 each.
    T=[[0]*(n+1) for _ in range(r+1)]
    T[0][0]=1
    for b in range(1,r+1):
        for k in range(1,min(n,b//3)+1):
            T[b][k]=k*(T[b-1][k]+comb(b-1,2)*T[b-3][k-1])
    out=Counter()
    for z in range(n):
        for o in range(n-z+1):
            for t in range(n-z-o+1):
                k=n-z-o-t; b=r-o-2*t
                if b<0 or T[b][k]==0:continue
                which=comb(n,z)*comb(n-z,o)*comb(n-z-o,t)
                low=factorial(r)//(factorial(b)*2**t)
                # H3 - (3n-r) = sum(K_i-3)_+.
                out[z,2*z+o,b-3*k]+=which*low*T[b][k]
    assert sum(out.values())==n**r
    return out,n**r


def diffused(n):
    L=lcm(*(comb(n,t) for t in range(n+1)))
    G=n//2; denom=2**n*L*8**G
    out=Counter()
    for s in range(n):
        q,t=divmod(2*n-2-2*s,n)
        for u in range(max(0,t+s-n),min(t,s)+1):
            weights=[0]*5
            for i,num in enumerate([n-s-t+u,t-u,s-u,u]):
                weights[i+q]=num
            c0,c1,c2,c3,c4=weights; g=min(c1,c3)
            w=(1+(s==0))*comb(n,s)*comb(s,u)*comb(n-s,t-u)*(L//comb(n,t))*8**(G-g)
            for h in range(g+1):
                pick=w*comb(g,h)*6**(g-h)
                for j in range(h+1):
                    out[c0+j,2*c0+c1+2*j-h,c4+j]+=pick*comb(h,j)
    assert sum(out.values())==denom
    return out,denom


def grid_data(n):
    A,da=occupancy(n);B,db=diffused(n)
    den=lcm(da,db)
    coords=[sorted(set(s[k] for s in B)) for k in range(3)]
    sizes=[len(ls) for ls in coords]
    steps=(sizes[1]*sizes[2],sizes[2],1)
    N=prod(sizes)
    def idx(z):
        location=[bisect_right(ls,x)-1 for ls,x in zip(coords,z)]
        assert min(location)>=0
        return sum(q*k for q,k in zip(location,steps))
    balance=[0]*N
    for dic,unit in [(A,den//da),(B,-(den//db))]:
        for z,v in dic.items():balance[idx(z)]+=unit*v
    assert sum(balance)==0
    return den,sizes,steps,balance


def audit_witness(sizes,steps,balance,witness):
    demand=sum(v for v in balance if v>0)
    for i,axis,x in witness:
        assert 0<=i<len(balance) and 0<=axis<3 and isinstance(x,int) and 0<x<=demand
        step=steps[axis]
        assert (i//step)%sizes[axis]>0
        balance[i]-=x;balance[i-step]+=x
    assert not any(balance)


def certify(n):
    den,sizes,steps,balance=grid_data(n)
    N=len(balance); src=N;sink=N+1
    need=sum(v for v in balance if v>0)
    net=Dinic(N+2); pointers=[]
    for i,value in enumerate(balance):
        if value>0:net.add(src,i,value)
        if value<0:net.add(i,sink,-value)
        for axis,step in enumerate(steps):
            if (i//step)%sizes[axis]>0:
                pos=len(net.g[i]);net.add(i,i-step,need);pointers.append((i,axis,pos))
    amount=net.flow(src,sink,need)
    if amount<need:
        return dict(n=n,passed=False,grid=sizes,deficit=need-amount,denominator=den)
    witness=[]
    for i,axis,pos in pointers:
        u=need-net.g[i][pos][1]
        if u:witness.append((i,axis,u))
    audit_witness(sizes,steps,balance.copy(),witness)
    data=json.dumps(dict(n=n,grid=sizes,denominator=den,edges=witness),separators=(',',':')).encode()
    folder=here/'grid-witnesses';folder.mkdir(exist_ok=True)
    path=folder/f'n{n}.json.gz'
    path.write_bytes(gzip.compress(data,mtime=0))
    return dict(n=n,passed=True,grid=sizes,active_edges=len(witness),bytes=path.stat().st_size,
                witness_sha256=hashlib.sha256(data).hexdigest())


if __name__=='__main__':
    for n in map(int,sys.argv[1:]):
        print(json.dumps(certify(n)),flush=True)
