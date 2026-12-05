"""Check the integer red/blue triangle capacities at each possible total edge count.

For fixed E an almost regular sequence maximizes the mixed-wedge sum. Each color's
triangle count is integral, so its cap is floored separately. On E modulo three,
the resulting upper bound is piecewise linear and concave about N*d*/2.
"""
from math import comb
from pathlib import Path
import json
from degree_table import table


def slack(n, a, b, edges):
    d, r = divmod(2*edges, n)
    mixed = (n-r)*d*(n-1-d) + r*(d+1)*(n-2-d)
    assert mixed % 2 == 0
    total_edges = n*(n-1)//2
    return ((a-1)*edges//3 + (b-1)*(total_edges-edges)//3
            + mixed//2 - n*(n-1)*(n-2)//6)


def edge_extrema(n, p, q, a, b):
    lo, hi = max(0,n-q), min(n-1,p-1)
    low, high = (n*lo+1)//2, n*hi//2
    if low>high:return []
    d = max(lo,min(hi,(3*(n-1)+a-b+3)//6))
    peak = n*d//2
    result=[]
    for residue in range(3):
        first=low+(residue-low)%3
        last=high-(high-residue)%3
        if first>last:continue
        left=peak-(peak-residue)%3
        for e in {max(first,min(last,left)),max(first,min(last,left+3))}:
            result.append((e,slack(n,a,b,e)))
    return sorted(result)


def verify_formula():
    count=0
    for n in range(3,19):
        for lo in range(n):
            for hi in range(lo,n):
                for a,b in [(1,1),(1,3),(2,6),(7,2),(3,3),(5,15),(20,1)]:
                    data=edge_extrema(n,hi+1,n-lo,a,b)
                    low,high=(n*lo+1)//2,n*hi//2
                    for r in range(3):
                        actual=[slack(n,a,b,e) for e in range(low,high+1) if e%3==r]
                        assert max(actual,default=None)==max((s for e,s in data if e%3==r),default=None),(n,lo,hi,a,b,r)
                    count+=1
    return count


def compute(size=10):
    simpler,_=table(size,True,True)
    values={}
    details=[]
    for k,l in sorted(((k,l) for k in range(1,size+1) for l in range(1,size+1)),key=lambda pair:(sum(pair),pair)):
        if min(k,l)==1:values[k,l]=1;continue
        if min(k,l)==2:values[k,l]=max(k,l);continue
        p,q,a,b=values[k-1,l],values[l-1,k],values[k-2,l],values[l-2,k]
        # At any displayed accepted N, every integer edge count is obstructed.
        for n in range(2,simpler[k,l]+1):
            data=edge_extrema(n,p,q,a,b)
            if not data or max(s for e,s in data)<0:
                values[k,l]=n
                if k<=l:
                    details.append(dict(k=k,l=l,n=n,previous=simpler[k,l],caps=[p,q,a,b],maxima=data))
                break
        else:raise ValueError((k,l))
    assert all(values[k,l]==values[l,k] for k,l in values)
    return details


if __name__=='__main__':
    count=verify_formula()
    cells=compute()
    obj=dict(method='fixed-edge maximum mixed wedges, separate integral triangle caps per colour',scope='computational consequence, formal degree-balancing and modulus lemmas pending',exhaustively_crosschecked_intervals=count,cells=cells)
    Path(__file__).with_name('edge_moment.json').write_text(json.dumps(obj,indent=2)+'\n')
    print('intervals exhaustively tested',count)
    print('stronger cells',[(v['k'],v['l'],v['previous'],v['n']) for v in cells if v['n']<v['previous']])
    print('diagonal',[v['n'] for v in cells if v['k']==v['l']])
