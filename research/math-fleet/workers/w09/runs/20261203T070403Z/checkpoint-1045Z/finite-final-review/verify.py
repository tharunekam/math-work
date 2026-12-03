"""Independent finite top-block audit, with no imports from the producer."""
from collections import Counter,defaultdict
from functools import lru_cache
from hashlib import sha256
from itertools import accumulate
from math import comb, gcd
from pathlib import Path
import json
import sys
base=Path(__file__).resolve().parents[1]/'root'/'finite_top'

def C(n,k):
    return comb(n,k) if 0<=k<=n else 0

@lru_cache(None)
def pmf(n,K,g):
    xs=range(max(0,K+g-n),min(g,K)+1)
    w=[C(K,i)*C(n-K,g-i) for i in xs]
    assert min(w)>0 and sum(w)==comb(n,g)
    unit=gcd(*w)
    return xs,[v//unit for v in w]

def make_local(g):
    direct=[[[0]*(g+1) for _ in range(g+1)] for _ in range(3*g+1)]
    hinges=[[[0]*(g+1) for _ in range(g+1)] for _ in (1,2)]
    for u in range(g+1):
        for v in range(g+1):
            L=2*u+v
            weights=( (g-u)*(g-v),(g-u)*v,u*(g-v),u*v )
            assert sum(weights)==g*g
            for j in (1,2):
                # Unnormalized binomial puts, summed from their definition.
                bp=sum((j-i)*C(L,i)*(g-1)**(L-i) for i in range(min(j,L+1)))
                cp=sum(w*max(0,j-i) for i,w in enumerate(weights))
                hinges[j-1][u][v]=(g**2*bp-g**L*cp)*g**(3*g-L)
            for d in range(2,L+1):
                gp=(g-1)**d*g*g*C(L,d)
                ct=sum(w*C(L-i,d) for i,w in enumerate(weights))
                direct[d][u][v]=gp-g**d*ct
    # The density is nonnegative outside this set of degrees on the whole square.
    filtered={d:m for d,m in enumerate(direct) if any(min(row)<0 for row in m)}
    return hinges,filtered

def check_order(matrix,U,V,wu,wv):
    # min(upper ideal mass) = total signed mass - max(lower ideal mass).
    # Sweep columns from low to high V. Their chosen lower-prefix heights decrease.
    m=len(U)
    best=[0]*(m+1)
    total=0
    for v,y in zip(V,wv):
        heights=[0]+list(accumulate(w*x[v]*y for w,x in zip(wu,(matrix[u] for u in U))))
        total+=heights[-1]
        suffix=list(accumulate(reversed(best),max))[::-1]
        best=[pre+bound for pre,bound in zip(heights,suffix)]
    return total-max(best)

def run(gmin,gmax):
    rows=defaultdict(list)
    want=set((n,n-s,g) for n in range(40,229) for s in range(n)
             if 0<=2*n-2-2*s<n and 34*(s-1)<31*(n-1)
             for g in range(gmin,gmax+1))
    source_hash=sha256((base/'check.py').read_bytes()).hexdigest()
    for lo,hi in [(2,15),(16,39)]:
        path=base/f'boxes-g{lo}-{hi}.jsonl'
        rec=json.loads((base/f'receipt-g{lo}-{hi}.json').read_text())
        assert rec['status']=='passed'
        assert rec['source_sha256']==source_hash and rec['certificate_sha256']==sha256(path.read_bytes()).hexdigest()
        data=[json.loads(l) for l in path.read_text().splitlines()]
        counts=Counter(z['method'] for z in data)
        assert counts['two_hinges']==rec['two_hinges']
        assert counts['all_gap_degrees']==rec['all_gap_degrees']
        assert len(data)==rec['accepted_boxes']
        assert sum(z['n_hi']-z['n_lo']+1 for z in data)==rec['covered_triples']==rec['expected_triples']
        for z in data:
            if gmin<=z['g']<=gmax:rows[z['g']].append(z)
    checked=Counter();triples=0
    for g in sorted(rows):
        hinges,direct=make_local(g)
        for z in rows[g]:
            low,high,k=z['n_lo'],z['n_hi'],z['k']
            assert z['b']==2*k-2 and z['s']=='n-k' and z['minimum_upper_set_mass']==0
            for n in range(low,high+1):
                want.remove((n,k,g))
                triples+=1
            assert low==high or low-k>=g
            U,wu=pmf(low,low-k,g);V,wv=pmf(high,2*k-2,g)
            if z['method']=='two_hinges': matrices=hinges
            else:
                assert z['method']=='all_gap_degrees'
                # Also check any negative-somewhere degree globally, even when identically zero on support.
                matrices=direct.values()
            for matrix in matrices:
                assert check_order(matrix,U,V,wu,wv)==0,(g,k,low,high,z['method'])
            checked[z['method']]+=1
    assert not want
    print(json.dumps(dict(g_range=[gmin,gmax],verified_boxes=sum(checked.values()),by_kind=checked,
                          verified_triples=triples,source_sha256=source_hash)),flush=True)

if __name__=='__main__':
    run(*(map(int,sys.argv[1:]) if len(sys.argv)>1 else (2,39)))
