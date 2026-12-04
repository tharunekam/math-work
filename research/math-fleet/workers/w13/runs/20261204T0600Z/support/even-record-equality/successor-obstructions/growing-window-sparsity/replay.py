from fractions import Fraction as F
from itertools import combinations
from math import comb, prod

def truncated(R,h,t):
    return sum(((-t)**q)*comb(R,q) for q in range(min(R,h)+1))

bonf=0
for R in range(41):
    for h in range(0,14,2):
        for t in (F(1,8),F(1,2),F(1,32)):
            assert (1-t)**R<=truncated(R,h,t)
            bonf+=1
cases=0;subsets=0;pointwise=0
for A in (1,6,16,35,360360):
    for B in (-23,0,117):
        for X in (37,121,300):
            for J in (1,3,5):
                P=[p for p in (7,11,13,17,19,23) if p>2*J and A%p]
                marks=[{p for p in P if any((A*i+B-j)%p==0 for j in range(J+1,2*J+1))} for i in range(1,X+1)]
                t=F(1,8);h=4
                actual=sum((1-t)**len(m) for m in marks)/X
                trunc=sum(truncated(len(m),h,t) for m in marks)/X
                independent=prod(1-t*J/p for p in P)
                err=F(0);tail=F(0);main=F(0)
                for q in range(len(P)+1):
                    for S in combinations(P,q):
                        D=prod(S);expected=F(X*J**q,D)
                        count=sum(set(S)<=m for m in marks)
                        assert abs(count-expected)<=J**q
                        subsets+=1
                        if q<=h:
                            main+=(-t)**q*expected/X
                            err+=t**q*J**q/X
                        else:tail+=t**q*J**q/D
                assert actual<=trunc<=main+err<=independent+tail+err
                for m in marks:
                    R=len(m)
                    for L in (0,2,4):
                        assert (1 if R<=L else 0)<=(1-t)**(R-L)
                        pointwise+=1
                cases+=1
print(f'bonferroni={bonf} cases={cases} subset_counts={subsets} indicator_checks={pointwise}')
