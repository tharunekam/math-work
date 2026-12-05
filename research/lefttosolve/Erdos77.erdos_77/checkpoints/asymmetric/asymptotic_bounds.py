"""Propagate rigorously sufficient degree-window exclusions on large Ramsey indices.

Each bound is checked at its final integer N. The search only locates witnesses,
so monotonicity of the test between witness orders is unnecessary.
"""
from math import comb,log,log2
from pathlib import Path
import json,sys
from degree_table import forbidden, table


def locate(p,q,a,b):
    top=p+q
    def blocked(n):
        return forbidden(n,p,q,a,b,True,True)
    possible=[]
    for parity in (0,1):
        final=top+(top%2!=parity)
        assert blocked(final)
        low=0
        high=(final-parity)//2
        while high-low>1:
            mid=(low+high)//2
            n=2*mid+parity
            if blocked(n):high=mid
            else:low=mid
        n=2*high+parity
        # Every returned upper bound directly invokes a checked graph obstruction.
        assert blocked(n)
        possible.append(n)
    return min(possible)


def large(size):
    bounds={(1,l):1 for l in range(1,size+1)}
    bounds.update({(2,l):l for l in range(2,size+1)})
    def at(k,l):return bounds[min(k,l),max(k,l)]
    for k in range(3,size+1):
        for l in range(k,size+1):
            bounds[k,l]=locate(at(k-1,l),at(k,l-1),at(k-2,l),at(k,l-2))
    exact,_=table(min(10,size),True,True)
    for (k,l),v in exact.items():assert at(k,l)==v
    sample=set([3,4,5,6,7,8,9,10,12,16,20,24,32,40,48,64,80,96,128,160,192,256,size])
    rows=[]
    for n in sorted(sample & set(range(3,size+1))):
        u=at(n,n)
        pascal=comb(2*n-2,n-1)
        rows.append(dict(k=n,bound=str(u),pascal=str(pascal),log2_gain=log2(pascal)-log2(u),root_upper=2**(log2(u)/n),pascal_root=2**(log2(pascal)/n)))
    return dict(scope='Finite lower-order recursion with exact witness validation at each new entry; these are upper bounds, and finite comparisons do not establish a limiting exponential base.',indices=size,ordered_covered=size*size,entries_verified=sum(1 for k,l in bounds if k>=3),diagonal=rows)


if __name__=='__main__':
    size=int(sys.argv[1]) if len(sys.argv)>1 else 128
    r=large(size)
    Path(__file__).with_name('asymptotic_bounds.json').write_text(json.dumps(r,indent=2)+'\n')
    print(r['entries_verified'],[(v['k'],round(v['log2_gain'],4),round(v['root_upper'],7)) for v in r['diagonal']],flush=True)
