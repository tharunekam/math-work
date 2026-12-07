"""Count weighted first-passage fibers by number of black initial sites."""
from collections import Counter
from math import comb
import json

def threshold(n):
    return n // 2 if n % 2 == 0 else 2 * ((n + 1) // 4) + 1

def last_index(n,k):
    odd=2*((k-2)//2)+1
    return n//2 if n%2==0 and odd<=n//2 else odd

def ones(d,k):
    return int(d<k) + k//2 - min(k,d+1)//2

def predicted(n,k):
    counts=Counter({0:1})
    for d in range(1,n-k+1):
        b=1+ones(d,k)
        f=n-d-k
        for j in range(f+1):
            counts[b+j]+=comb(f,j)
    if threshold(n)<k:
        d=n-last_index(n,k)
        counts[ones(d,k)]+=1
    return +counts

def evolve(x,n):
    mask=(1<<n)-1
    left=((x<<1)&mask)|(x>>(n-1))
    right=(x>>1)|((x&1)<<(n-1))
    return left^(x|right)

def main():
    max_n=17
    tested=0
    for n in range(1,max_n+1):
        counts=[Counter() for _ in range(n+1)]
        for seed in range(1<<n):
            tested+=1
            x=seed
            weight=seed.bit_count()
            for k in range(1,n+1):
                if x&1:break
                counts[k][weight]+=1
                x=evolve(x,n)
        for k in range(1,n+1):
            assert counts[k]==predicted(n,k),(n,k,counts[k],predicted(n,k))
    print(json.dumps({'sizes':list(range(1,max_n+1)),'complete_seeds':tested,'per_weight_counts':'passed','size_horizon_pairs':max_n*(max_n+1)//2},indent=2))
if __name__=='__main__':main()
