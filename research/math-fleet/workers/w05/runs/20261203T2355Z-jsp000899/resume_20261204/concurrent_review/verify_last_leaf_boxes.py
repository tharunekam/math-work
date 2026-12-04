"""Recheck the last rank systems with exact fractions and a six-cosine expansion."""
from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path
import sys

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "matching_rigidity"))
from thirteen_two_pins import candidates


def arctan_bounds(den):
    low = sum((F((-1) ** j, (2*j+1) * den ** (2*j+1)) for j in range(12)), F(0))
    return low, low + F(1, 25 * den ** 25)


lo5, hi5 = arctan_bounds(5)
lo239, hi239 = arctan_bounds(239)
PI_LOW = 16*lo5 - 4*hi239
PI_HIGH = 16*hi5 - 4*lo239
assert F(31415926, 10**7) < PI_LOW <= PI_HIGH < F(31415927, 10**7)
PI_LOW, PI_HIGH = F(31415926, 10**7), F(31415927, 10**7)


@lru_cache(None)
def cosine(frac):
    assert 0 <= frac <= 1
    # Taylor coefficients alternate. Evaluate each odd term at the upper
    # argument for a lower bound, and each even term at the lower argument.
    # This remains sound even if the upper angular approximation exceeds pi.
    sq_lo, sq_hi = (PI_LOW*frac)**2, (PI_HIGH*frac)**2
    low = high = term_lo = term_hi = F(1)
    for j in range(1, 11):
        term_lo *= sq_lo / (2*j*(2*j-1))
        term_hi *= sq_hi / (2*j*(2*j-1))
        if j % 2:
            low -= term_hi
            high -= term_lo
        else:
            low += term_lo
            high += term_hi
    low -= term_hi * sq_hi / (22*21)
    return low, high


@lru_cache(None)
def diagonal(a, m, c):
    # Expand the squared modulus of 1-e^(-ia)+e^(-i(a+m))-e^(-i(a+m+c)).
    positive = (a+m, m+c)
    negative = (a, m, c, a+m+c)
    lower = 4+2*sum(cosine(t)[0] for t in positive)-2*sum(cosine(t)[1] for t in negative)
    upper = 4+2*sum(cosine(t)[1] for t in positive)-2*sum(cosine(t)[0] for t in negative)
    return lower, upper


def examine(equations, counts):
    p,q,r = counts
    stack = [(F(0), F(1,13), F(0), F(1,3), 0)]
    cells = 0
    while stack:
        x,X,y,Y,level = stack.pop()
        cells += 1
        lo = [x, max(y,x), max(y,x,(1-p*X-q*Y)/r)]
        hi = [min(X,Y,(1-p*x-q*y)/r), min(Y,(1-p*x-q*y)/r), min(F(1,3),(1-p*x-q*y)/r)]
        if any(l>u for l,u in zip(lo,hi)):
            continue

        @lru_cache(None)
        def enclose(descriptor):
            if isinstance(descriptor,int):
                return 2-2*cosine(lo[descriptor])[1], 2-2*cosine(hi[descriptor])[0]
            a,mid,c = descriptor
            ml,mh = sum((lo[i] for i in mid), F(0)), min(F(1,3),sum((hi[i] for i in mid),F(0)))
            if ml>mh:
                return None
            # Increasing in either outer angle; decreasing in the middle.
            return diagonal(lo[a],mh,lo[c])[0], diagonal(hi[a],ml,hi[c])[1]

        for left,right in equations:
            a,b=enclose(left),enclose(right)
            if a is None or b is None or a[0]>b[1] or a[1]<b[0]:
                break
        else:
            assert level<32
            if X-x>=Y-y:
                cut=(x+X)/2
                stack.extend(((x,cut,y,Y,level+1),(cut,X,y,Y,level+1)))
            else:
                cut=(y+Y)/2
                stack.extend(((x,X,y,cut,level+1),(x,X,cut,Y,level+1)))
    return cells


if __name__=="__main__":
    assignments=list(candidates())
    cases={(pairs,counts) for pairs,word,counts in assignments}
    assert (len(assignments),len(cases)) == (50,28)
    visits = sorted(examine(eqs,counts) for eqs,counts in cases)
    print("All",len(cases),"systems excluded with exact rational arithmetic.")
    print("Cell counts in increasing order:", *visits)
    print("Total cells",sum(visits))
