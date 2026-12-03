"""Explore the conjectural uniform-gap bridge; this does not prove it."""
import random,json,sys
from search import minimal

def trial(maximum,seed,p=0.0):
    rng=random.Random(seed);coins=[1,2,4,8,13];reps=[()]
    for n in range(1,14):
        _,rs=minimal([c for c in coins if c<=n],reps,n)
        if n in coins:reps.append((n,))
        else:
            assert len(rs)==1
            reps.append(next(iter(rs)))
    for n in range(14,maximum+1):
        _,rs=minimal(coins,reps,n)
        if len(rs)>1 or n==maximum or rng.random()<p:
            coins.append(n);reps.append((n,))
        else:reps.append(next(iter(rs)))
    for n in range(maximum+1,maximum+maximum*2+1):
        _,rs=minimal(coins,reps,n)
        if len(rs)>1:
            return {'max':maximum,'gap':n-maximum,'coins':coins,'tie':list(rs),'p':p,'seed':seed}
        reps.append(next(iter(rs)))
    return {'max':maximum,'gap':None,'coins':coins,'p':p,'seed':seed}

if __name__=='__main__':
    records=[]
    for M in [20,30,50,100,200,500]:
        best=None
        for p in [0,.001,.01,.05,.2]:
            for seed in range(10):
                x=trial(M,seed,p)
                if best is None or x['gap'] is None or x['gap']>best['gap']:best=x
        records.append(best)
        print(json.dumps(best),flush=True)
