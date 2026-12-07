from collections import Counter
from itertools import combinations_with_replacement, product
from math import gcd
import json


def bh(row,h):
    seen=set()
    for xs in combinations_with_replacement(row,h):
        val=sum(xs)
        assert val not in seen
        seen.add(val)
    return len(seen)


def admissible(h,row):
    out=[]
    for m in range(1,h):
        for n in range(m+1,h):
            if m+n>h or gcd(m,n)!=1:
                continue
            primitive=Counter(m*a-n*b for a,b in product(row,repeat=2) if a!=b)
            all_values=Counter(m*a-n*b for a,b in product(row,repeat=2))
            sums = {m*a+n*b for a,b in product(row,repeat=2)}
            assert max(primitive.values()) == max(all_values.values()) == 1
            assert len(sums) == len(row)**2
            out.append([m,n,max(primitive.values()),max(all_values.values())])
    return out


def counter(h,m,n,N):
    B=max(10*h*(m+n+1)+1,n*n+2)
    powers=[B**(j+2) for j in range(N)]
    row=[a for t in powers for a in (m*t,n*t+1)]
    total=bh(row,h)
    outer={m*a for a in row}
    assert not outer.intersection(n*a for a in row)
    d1=Counter(m*(a-b) for a,b in product(row,repeat=2))
    d2=Counter(n*(a-b) for a,b in product(row,repeat=2))
    num=sum(v*d2[d] for d,v in d1.items())
    den=len(row)**2
    assert num>=den+N*(N-1)
    return {'order':h,'slope':[m,n],'blocks':N,'verified_multisets':total,
            'overlap':0,'mixed_fourth_numerator':num,'mixed_fourth_denominator':den}


def transverse():
    h=3
    row=[3,8,26,43,107,161,267,568]
    bh(row,h)
    vv=[(1,0),(0,1),(1,1),(1,2),(2,1)]
    F=[(a*x,a*y) for x,y in vv for a in row]
    hist=Counter((x-u,y-v) for x,y in F for u,v in F if (x,y)!=(u,v))
    G=max(hist.values())
    assert G<=len(vv)**2
    mult=2*max(max(abs(x),abs(y)) for x,y in hist)+1
    image=[x+mult*y for x,y in F]
    projected=Counter(x-y for x,y in product(image,repeat=2) if x!=y)
    assert sorted(projected.values())==sorted(hist.values())
    return {'roles':len(vv),'frequencies':len(F),'bounded_vector_multiplicity':G,
            'scalar_projection_multiplier':mult,'all_histogram_bins_matched':len(hist)}


data={'admissible':{h:admissible(h,[(h+1)**k for k in range(7)]) for h in range(2,9)},
      'forbidden':[counter(h,m,n,7) for h,m,n in [(2,1,2),(3,1,3),(3,2,3),(4,2,3),(5,1,5)]],
      'directions':transverse()}
print(json.dumps(data,indent=2))
