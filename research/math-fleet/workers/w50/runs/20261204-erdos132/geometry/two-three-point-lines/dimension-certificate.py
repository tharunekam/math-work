"""Audit all height-one common divisors of two different five-pin length collisions."""
import json
from collections import defaultdict
from itertools import combinations
from sympy import symbols, factor_list, gcd, Poly
a,b,t,c=symbols('a b t c')
lengths=[1,a*a,(a-1)**2,t,t*b*b,t*(b-1)**2,1+t-2*c,a*a+t-2*a*c,1+t*b*b-2*b*c,a*a+t*b*b-2*a*b*c]
def go():
    bad=[a,a-1,b,b-1,t]
    pairs=list(combinations(range(10),2))
    differences=[Poly(lengths[j]-lengths[i],a,b,t,c) for i,j in pairs]
    factors=defaultdict(list)
    for ij,p in zip(pairs,differences):
        for f,m in factor_list(p)[1]:factors[str(f.monic().as_expr())].append(ij)
    repeated={f:p for f,p in factors.items() if len(p)>1}
    assert set(repeated)==set(map(str,bad))
    coprime=0;common=0
    for i,j in combinations(range(45),2):
        h=gcd(differences[i],differences[j])
        if not h.total_degree():coprime+=1;continue
        common+=1
        for f in bad:
            p=Poly(f,a,b,t,c)
            while not h.rem(p):h=h.exquo(p)
        assert h.total_degree()==0
    return {'collisionEquations':45,'distinctEquationPairs':coprime+common,'globallyCoprime':coprime,'commonOnlyOnDegeneratePins':common,'repeatedFactors':repeated}
if __name__=='__main__':print(json.dumps(go(),indent=2))
