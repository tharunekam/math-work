"""Check cut validity on all small sets, and discovery against exhaustive subsets."""
from itertools import product
import json
import numpy as np
from flow_cut import Cut, PairGraph


def fibers(g, x, edges):
    r=np.bincount(g.s,weights=2*edges,minlength=g.sums)
    r[::2]+=x
    d=np.bincount(g.h,weights=edges,minlength=g.n+1)
    return r,d


def value(g,cut,x,r,d):
    rr,dd,xx,b=g.decode(cut)
    return sum(v*r[s] for s,v in rr.items())+sum(v*d[h] for h,v in dd.items())+sum(v*x[a] for a,v in xx.items())-b


def brute(g,x,r,d):
    rep=r.copy(); rep[::2]-=x
    low=np.maximum(0,x[g.a]+x[g.b]-1)
    high=np.minimum(x[g.a],x[g.b])
    best=0
    for s_bits in product([False,True],repeat=g.sums):
        ss=np.asarray(s_bits)
        for h_bits in product([False,True],repeat=g.n):
            hh=np.r_[False,h_bits]
            leave=ss[g.s]&~hh[g.h]
            enter=~ss[g.s]&hh[g.h]
            gap=rep[ss].sum()-2*d[hh].sum()-2*high[leave].sum()+2*low[enter].sum()
            best=max(best,gap)
    return best


def main():
    rng=np.random.default_rng(53819)
    feasible=0
    cuts=0
    brute_cases=0
    all_valid=0
    for n in [3,5,7]:
        g=PairGraph(n)
        points=np.asarray(list(product([0,1],repeat=n+1)))
        for x in points:
            r,d=fibers(g,x,x[g.a]*x[g.b])
            assert g.separate(x,r,d)[0] is None
            feasible+=1
        for _ in range(10):
            x=rng.integers(0,11,g.n+1)/10
            lo=np.maximum(0,x[g.a]+x[g.b]-1)
            hi=np.minimum(x[g.a],x[g.b])
            far1=np.where(rng.integers(0,2,len(g.a)),lo,hi)
            far2=np.where(rng.integers(0,2,len(g.a)),lo,hi)
            r,_=fibers(g,x,far1)
            _,d=fibers(g,x,far2)
            cut,excess=g.separate(x,r,d)
            if n==3:
                assert abs(brute(g,x,r,d)-excess)<1e-7
                brute_cases+=1
            if cut:
                cuts+=1
                for real in points:
                    rr,dd=fibers(g,real,real[g.a]*real[g.b])
                    assert value(g,cut,real,rr,dd)<=0
                    all_valid+=1
    print(json.dumps({"feasible_indicator_tests":feasible,"exhaustive_cut_searches":brute_cases,
                      "separating_cuts":cuts,"independent_cut_validity_tests":all_valid},indent=2))


if __name__=="__main__":
    main()
