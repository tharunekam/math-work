"""Independent exact replay of a residue-cover search on a finite witness set."""
import argparse
from pathlib import Path
from functools import lru_cache
import json
import numpy as np

MASK=(1<<64)-1

def words(seed):
    while True:
        seed=(seed+0x9e3779b97f4a7c15)&MASK
        v=seed
        v=((v^(v>>30))*0xbf58476d1ce4e5b9)&MASK
        v=((v^(v>>27))*0x94d049bb133111eb)&MASK
        yield v^(v>>31)

def generate(count,parity,seed,span):
    stream=words(seed)
    result=[]
    while len(result)<count:
        s=2+next(stream)%span;t=2+next(stream)%span
        odd_s,odd_t=bool(s%3),bool(t%3)
        if not(odd_s or odd_t) or (odd_s==odd_t)!=bool(parity):continue
        if not parity and s%6 in (2,4) and t%6==0:continue
        result.append((s,t))
    return np.array(result,dtype=np.int64).T

def fib_period_values(q):
    vals=[]
    a,b=0,1
    while not vals or (a,b)!=(0,1):
        vals.append(a);a,b=b,(a+b)%q
    return np.array(vals,dtype=np.int64)

def replay(args):
    s,t=generate(args.count,args.parity,args.seed,args.span)
    primes=tuple(map(int,Path(args.core).read_text().split()))
    bins={}
    for p in primes:
        vs=fib_period_values(p)
        bins[p]=(vs[s%len(vs)]+vs[t%len(vs)]**2)%p
    stats=dict(nodes=0,cuts=0,weighted_cuts=0,depth=0)
    def dfs(rows,remaining,depth):
        stats["nodes"]+=1;stats["depth"]=max(stats["depth"],depth)
        if not len(rows):return True
        if not remaining:return False
        weight=np.ones(len(rows),dtype=np.int64)
        optimize=(depth>=2 and len(rows)>=100)
        for it in range(1+(args.iters if optimize else 0)):
            maxima=[];loads=np.zeros_like(weight);all_bins={}
            for p in remaining:
                rs=bins[p][rows]
                h=np.zeros(p,dtype=np.int64)
                np.add.at(h,rs,weight)
                r=int(h.argmax())
                maxima.append(int(h[r]));all_bins[p]=h
                if optimize:loads+=(rs==r)
            total=int(weight.sum());cap=sum(maxima)
            if cap<total:
                stats["cuts"]+=1;stats["weighted_cuts"]+=int(it>0)
                return False
            if not optimize or it==args.iters or (it==0 and cap>2*total):break
            old_high=weight.max()
            if not it:weight.fill(256)
            weight=np.where(loads==0,weight+np.maximum(1,weight//5),
                    np.where(loads>1,np.maximum(1,weight*5//(4+loads)),weight))
            if old_high>9000:weight=np.maximum(1,weight//2)
        i=int(np.argmax(maxima));p=remaining[i]
        elig=np.where(all_bins[p]>=max(1,total-(cap-maxima[i])))[0]
        for r in elig:
            if dfs(rows[bins[p][rows]!=r],remaining[:i]+remaining[i+1:],depth+1):return True
        return False
    feasible=dfs(np.arange(args.count),primes,0)
    return {"cover":feasible,"count":args.count,"parity":args.parity,"prime_count":len(primes),**stats}

if __name__=="__main__":
    a=argparse.ArgumentParser()
    for key,kind in (("count",int),("parity",int),("seed",int),("core",str),("span",int),("iters",int)):
        a.add_argument(key,type=kind)
    print(json.dumps(replay(a.parse_args()),sort_keys=True))
