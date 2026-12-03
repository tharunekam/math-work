"""Independent exact certification of 38 large-dimension reference grids."""
import json
from fractions import Fraction as Q
from itertools import accumulate
from math import comb,gcd,lcm
from functools import lru_cache,reduce
from pathlib import Path

@lru_cache(None)
def choose(n,k):
    return comb(n,k) if n>=k>=0 else 0

def measure(g,theta,N):
    v=[Q(1)]
    for k in range(g):
        assert theta*N>k
        # Affine-fractional in 1/n, so consider both endpoint ratios when defined.
        cand=[theta/(1-theta)]
        if (1-theta)*N>g-k-1:
            cand+=[(theta*N-k)/((1-theta)*N-(g-k-1))]
        v.append(v[-1]*Q(g-k,k+1)*min(cand))
    den=lcm(*(w.denominator for w in v))
    return [int(w*den) for w in v]

def max_lower(weights):
    # Lower sets, scanned from largest row to smallest. Their selected row
    # lengths are nondecreasing. Compute the maximum from left-prefix sums.
    g=len(weights)
    prior=[0]*(g+1)
    for row in reversed(weights):
        prefix=list(accumulate([0]+row))
        prior=[p+z for p,z in zip(prefix,accumulate(prior,max))]
    return max(prior)

def run(i,N,ta,tb):
    p=measure(i,ta,N);q=measure(i,2-2*tb-Q(2,N),N)
    tested=0;neg=0
    for d in range(2,3*i+1):
        rows=[];base=(i-1)**d;den=i**d
        for u in range(i+1):
            wr=[]
            for v in range(i+1):
                L=2*u+v
                # Coefficients g² times Pr(designated count=t), t=0,1,2,3.
                probs=[(i-u)*(i-v),(i-u)*v,u*(i-v),u*v]
                B=sum(w*choose(L-t,d) for t,w in enumerate(probs))
                delta=i*i*base*choose(L,d)-den*B
                wr.append(p[u]*q[v]*delta)
            rows+= [wr]
        tested+=1
        if any(x<0 for row in rows for x in row):neg+=1
        assert sum(map(sum,rows))==max_lower(rows),(i,d)
    return tested,neg

if __name__=='__main__':
    path=Path(__file__).resolve().parents[1]/'uniform'/'top-boxes-n229.jsonl'
    result=[]
    for record in map(json.loads,open(path)):
        g=record['g'];N=record['N']
        assert record['status']=='proved' and N==229 and g==len(result)+2
        start=Q(1,2)-Q(1,2*N);stop=Q(31,34)+Q(3,34*N)
        cur=start;tests=0;neg=0
        for a,b in record['intervals']:
            a,b=Q(a),Q(b);assert cur==a<b
            j,k=run(g,N,a,b);tests+=j;neg+=k;cur=b
        assert cur==stop
        result.append({'g':g,'all_gap_degrees_checked':tests,'grids_having_a_negative_entry':neg})
    assert len(result)==38
    print(json.dumps(result))
