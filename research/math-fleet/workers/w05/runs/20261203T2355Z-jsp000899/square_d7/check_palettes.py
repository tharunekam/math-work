"""For a fully specified real algebraic palette test all sites and compatible subsets."""
import json,sys
from itertools import combinations
from functools import lru_cache
import sympy as s

def analyze(entries):
    V=tuple(map(s.sympify,entries))
    radicals={a for e in V for a in e.atoms(s.Pow) if a.exp==s.Rational(1,2)}
    K=s.QQ.algebraic_field(*radicals) if radicals else s.QQ
    palette={K.from_sympy(v) for v in V}
    zero,one=K.zero,K.one
    seed=((one,zero),(-one,zero),(zero,one),(zero,-one))
    def d(p,q):return (p[0]-q[0])**2+(p[1]-q[1])**2
    def det(a,b,c):return (a[0]-c[0])*(b[1]-c[1])-(a[1]-c[1])*(b[0]-c[0])
    # Difference of opposite pinned lengths is four times the signed coordinate.
    shifts={(a-b)/(4*one) for a in palette for b in palette}
    sites=[(x,y) for x in shifts for y in shifts if (x,y) not in seed and
           all(d((x,y),p) in palette for p in seed) and
           all(det(a,b,(x,y)) for a,b in combinations(seed,2))]
    # All unordered proposed additions are checked against every selected seed
    # and every previous selected new point.
    n=len(sites);neighbors={i:sum(1<<j for j in range(i+1,n) if d(sites[i],sites[j]) in palette and
                  all(det(v,sites[i],sites[j]) for v in seed)) for i in range(n)}
    invalid={ (i,j):sum(1<<k for k in range(j+1,n) if not det(sites[i],sites[j],sites[k]))
             for i in range(n) for j in range(i+1,n)}
    best=0
    def count(chosen,can):
        nonlocal best
        best=max(best,len(chosen))
        while can and len(chosen)+can.bit_count()>best:
            bit=can&-can;can^=bit;i=bit.bit_length()-1
            rest=can&neighbors[i]
            for j in chosen:rest &= ~invalid[j,i]
            count(chosen+[i],rest)
    count([], (1<<n)-1)
    return {'eligible_extra_sites':n,'max_sites_with_square':4+best}
if __name__=='__main__':
    r=json.load(open(sys.argv[1]));print(json.dumps([{'squared':p['squared'],**analyze(p['squared'])} for p in r['palettes']],indent=2))
