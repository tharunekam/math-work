"""Projective common poles for converting a D(1) bipartite graph to square sums."""
from fractions import Fraction as F
from math import isqrt
from itertools import combinations
import json,sys

STRONG_SEXTUPLE = tuple(map(F, ["30464/2223","22815/5168","361/7956",
    "85524782446417734784/49119640878715960913",
    "1109399105264038520087475/565847599498889841441728368",
    "1041549956821050484783754075/22270355431796012122144368"]))
SOURCE = "https://web.math.pmf.unizg.hr/~duje/pdf/strongDKP.pdf"

def rational_square(q):
    return q >= 0 and isqrt(q.numerator)**2 == q.numerator and isqrt(q.denominator)**2 == q.denominator

def can_lift(m,n,left,right,squares,mod):
    for xs, first, second in [(left,m,-n),(right,n,m)]:
        # Each divided linear form (first + x * second)/first must be a square.
        # Products for distinct x remove the square factor first^2, retaining
        # information at first=0 mod p, including the two endpoints of P^1.
        numerators=[(x.denominator * first + x.numerator * second)*x.denominator % mod for x in xs]
        if any(first*z%mod not in squares for z in numerators):return False
        if any(x*y%mod not in squares for x,y in combinations(numerators,2)):return False
    return True

def local_test(left,right,p,e):
    mod=p**e
    squares={x*x%mod for x in range(mod)}
    finite=[m for m in range(mod) if can_lift(m,1,left,right,squares,mod)]
    poles=[n for n in range(0,mod,p) if can_lift(1,n,left,right,squares,mod)]
    return {'prime':p,'exponent':e,'finite':len(finite),'infinite':len(poles),'total':len(finite)+len(poles)}

def build():
    T=STRONG_SEXTUPLE
    assert all(rational_square(1+a*b) for a,b in combinations(T,2))
    assert [i for i,a in enumerate(T) if rational_square(1+a*a)] == [0,1]
    checks=[]
    prime_powers=[(2,3),(2,5),(2,8),(3,2),(3,4),(3,6),(5,2),(5,3),(7,2),(7,3)]
    prime_powers += [(p,1) for p in range(11,120) if all(p%d for d in range(2,isqrt(p)+1))]
    assignments=[([0,1],[0,1])]
    for left in combinations(range(2,6),2):
        right=[i for i in range(2,6) if i not in left]
        assignments.append(([0,1,*left],[0,1,*right]))
    for left,right in assignments:
        outcomes = [local_test([T[i] for i in left],[T[i] for i in right],p,e) for p,e in prime_powers]
        checks.append({'left':left,'right':right,'checks':outcomes,'obstructions':[r for r in outcomes if not r['total']]})
    return {'source':SOURCE,'sextuple':list(map(str,T)),'assignments':checks}

if __name__=='__main__':
    result=build()
    with open(sys.argv[1],'w') as f:json.dump(result,f,indent=1);f.write('\n')
    for r in result['assignments']:print(r['left'],r['right'],[(v['prime'],v['exponent']) for v in r['obstructions']])
