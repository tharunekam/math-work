"""Independent direct subset enumeration of the exact n=7 two-chain witness."""
from math import comb
import json


def choose(a,b):return comb(a,b) if 0<=b<=a else 0


def right_coefficient(n,p,q):
    beta=(2*n+2,)*(n-3);m=2*n-2;total=0;terms=[]
    for mask in range(1<<n):
        s=mask.bit_count()
        es=([m]*n if s==n else
            [2*(n-1-s)+2*n*((mask>>i)&1) for i in range(n)])
        value=choose(es[2],q)*choose(es[1]+es[2]-q,p)
        tail=0;chosen=0
        for e,b in zip(reversed(es[3:]),reversed(beta)):
            tail+=e;value*=choose(tail-chosen,b);chosen+=b
        total+=value
        if value:terms.append({'mask':mask,'input_exponents':es,'coefficient':value})
    return total,terms


if __name__=='__main__':
    from pairshift_dp import quotient_coefficient
    n=7;m=2*n-2
    A,termsA=right_coefficient(n,n,n+2)
    B,termsB=right_coefficient(n,n+1,n+1)
    R=2*(n+2)*A-(n+1)*B
    predicted=comb(2*n+2,n+1)*(n-1)*(n+1)*(n+2)//2
    ex=(4,n,n,*((2*n+2,)*(n-3)))
    got=quotient_coefficient(n,ex)
    assert R==predicted and got==-n**m*predicted
    print(json.dumps({'n':n,'exponents':ex,'lhs_zero_support_reason':
         'pair needs >=3 summands and other branch >=2n-4; total>2n-2',
         'right_A':A,'right_B':B,'terms_A':termsA,'terms_B':termsB,
         'right_quotient':R,'scaled_quotient':got,'formula_agrees':True,
         'independent_branch_DP_agrees':True},indent=2))
