"""Exact exhaustive scalar comparison for all m=4,...,20 in the binary/ternary bound."""
from fractions import Fraction
from math import comb
import json

def run(m):
    N=comb(m,3);K=comb(m-1,2);R=comb(m-1,3)
    possibilities=[]
    for h in range(1,R+1):
        r=max(3,(2*h+6)//7)
        while h>(1<<r)-1 or h>(1<<(r-1))+5:r+=1
        if r>=h:continue
        upper=Fraction(3,2)**h*min(Fraction(m-3,m)**h,Fraction(N-h,N)**K)
        lower=4*Fraction(3,2)**(2*(r+1))
        possibilities.append((upper/lower,h,r))
    if not possibilities:return {'m':m,'zero_admissible_pairs':True}
    q,h,r=max(possibilities);assert q<1
    return {'m':m,'R':R,'h_at_maximum':h,'min_binary_interface_rank':r,'exact_max_squared_bound_ratio':
            [str(q.numerator),str(q.denominator)],'approximation':float(q),'coarse_scalar_cases':len(possibilities)}
if __name__=='__main__':
    print(json.dumps([run(m) for m in range(4,21)],indent=2))
