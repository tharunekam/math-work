"""Two-angle pure C7 diameter cycles. The nonconstant binary necklaces
up to dihedral operations and color exchange are derived from all words and tested by a reciprocal polynomial."""
from itertools import product
from flint import fmpz_poly
import json

def canonical(w):
    return min(tuple(v[(i+j*d)%7] for j in range(7)) for v in (w,tuple(1-x for x in w))
               for i in range(7) for d in (1,-1))
def census():
    out=[]
    for w in sorted({canonical(w) for w in product((0,1),repeat=7) if len(set(w))==2}):
        m=w.count(0);n=7-m
        e=[0]
        for h in w:e.append(e[-1]+(n if h==0 else -m))
        assert e[-1]==0 and len({q%7 for q in e[:-1]})==7
        powers=e[:-1];low=min(powers);a=[0]*(max(powers)-low+1)
        for k in powers:a[k-low]+=1
        f=fmpz_poly(a);g=f.gcd(fmpz_poly(a[::-1]))
        factors=[list(map(int,P.coeffs())) for P,_ in g.factor()[1]]
        out.append(dict(word=''.join(map(str,w)),exponents=powers,reciprocal_factors=factors))
    return out
if __name__=='__main__':print(json.dumps(census(),separators=(',',':')))
