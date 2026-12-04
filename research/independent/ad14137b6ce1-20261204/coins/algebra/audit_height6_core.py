"""Independent small-domain checks and exact tail evaluation for the paper audit."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, combinations_with_replacement
from math import comb
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "height6"))
import search_height6 as original


def reference_forbidden(s, bits, milli):
    powers = tuple(1 << i for i in range(bits))
    result = set()
    for w in range(1, 6):
        for U in combinations(powers, w):
            for h in range(1, w+1):
                prefix = U[-h:]
                j = s-(prefix[0].bit_length()-1)
                room = original.room(h, j)
                if (1 << h)*prefix[0] > (1 << s) or room is None:
                    break
                if Fraction(sum(prefix),1 << s)+room >= Fraction(milli,1000):
                    break
            else:
                for k in range(w+1):
                    for V in combinations(powers,k):
                        dist=abs(sum(U)-sum(V))
                        if 0 < dist < 1 << bits:
                            result.add(dist)
    return result


def binomial_tail(start, k):
    return Fraction(2,1 << start)*sum(comb(start,i) for i in range(k+1))


def tail_by_intersections(start, m):
    """Expand M_j squared by the intersection size of two subsets."""
    D=(4**(2*m+1)-1)//3
    coeff=Counter({0:D+(1 << (m+1))})
    for i in range(m+1):
        for k in range(m+1):
            for ell in range(max(i,k),i+k+1):
                pairs = comb(ell,i)*comb(i,i+k-ell)
                coeff[ell]+=2*(m+1-i)*(m+1-k)*pairs
    return sum(v*binomial_tail(start,k) for k,v in coeff.items())


if __name__ == "__main__":
    domains=0
    for s,bits,milli in [(6,6,500),(11,6,980),(19,8,780),(24,6,850)]:
        mask,_,_=original.banned_prefix(s,bits,milli)
        got={n for n in range(1,1 << bits) if mask >> n & 1}
        assert got == reference_forbidden(s,bits,milli)
        domains += 1
    weights_tested=0
    for s in range(2,7):
        E=set()
        powers=[1 << i for i in range(s+1)]
        for k in range(6):
            E.update(sum(row) for row in combinations_with_replacement(powers,k))
        assert sorted(E)==original.residuals(s)
        for W,d,shift in [(5,4,0),(14,5,2),(10,3,1)]:
            bins={}
            for c in range(-max(E),W):
                n = sum(0<=c+e<W for e in E)
                idx=(c+shift)//d
                bins[idx]=max(bins.get(idx,0),n)
            expected=Counter(b for b in bins.values() if b>0)
            assert expected==original.weights(original.event_segments(E,W),d,shift)
            weights_tested+=1
    for m in (4,5):
        for s in (38,39,44,45,60):
            assert tail_by_intersections(s,m)==original.fingerprint_tail(s,m)
    for h,start in [(3,7),(4,7),(5,15)]:
        xs=[original.room(h,j) for j in range(start,100)]
        assert all(v>=w for v,w in zip(xs,xs[1:]))
    stages=tail_by_intersections(44,5)
    reserve=max(original.room(5,44),original.room(4,43),original.room(3,42))
    print("independent mask domains", domains, "independent weight tables", weights_tested)
    print("fingerprint44", stages, float(stages))
    print("drop reserve44",reserve,float(reserve))
    print("sufficient total44",stages+reserve,float(stages+reserve))
