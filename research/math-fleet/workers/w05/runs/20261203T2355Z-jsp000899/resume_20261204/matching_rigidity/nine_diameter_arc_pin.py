"""Nine equally spaced circular sites with their full eight-chord palette."""
from itertools import permutations
from sympy import Poly,QQ,symbols
w=symbols("w");P=lambda a:Poly(a,w,domain=QQ)
T=[P(2),P(w)]
for j in range(2,17):T.append(P(w)*T[-1]-T[-2])
old=[P(2)-T[2*j] for j in range(1,9)]
def run():
 count=0; nonconstant=0; rem=[]
 for q in range(1,9):
    projections=[T[abs(2*j-q)] for j in range(9)]
    j0=q//2
    j1=j0-1 if j0 else 2
    den=projections[j0]-projections[j1]
    for a,b in permutations(old,2):
        num=b-a
        f=den*den*(P(1)-a)+num*num-num*den*projections[j0]
        count+=1
        assert not f.is_zero
        f=f.sqf_part()
        removable=den*num*(num-den)*(num+den)*P(w)*P(w-1)
        f=f.exquo(f.gcd(removable))
        for c in projections:
            if f.degree()<=0:break
            product=P(1)
            for v in old:
                product=(product*(den*den*(P(1)-v)+num*num-num*den*c)).rem(f)
            f=f.gcd(product)
        if f.degree()<1:continue
        nonconstant+=1
        for g,_ in f.factor_list()[1]:
            if g.count_roots(0,1):
                rem.append((q,old.index(a)+1,old.index(b)+1,g.as_expr()))
 print("cases",count,"nonconstant final gcds",nonconstant)
 assert count==448 and nonconstant==0
if __name__=="__main__":run()
