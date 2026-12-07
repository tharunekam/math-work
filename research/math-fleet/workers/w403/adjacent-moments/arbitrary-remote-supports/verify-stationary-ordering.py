"""Check finite equal-base-count gap-two cases with exact Fraction arithmetic."""
from fractions import Fraction
from math import isqrt
import json

def audit():
    passed=[];sizes=[]
    for a in range(4,20):
        K=2**a
        candidates=range(2,isqrt(16*K-1)+1,2)
        sizes.append([a,len(candidates)])
        for m in candidates:
            ratio=Fraction(K*(m+1)*(m+2),2*(K+m)*(K+m+1))
            if 1-Fraction(4,K*(m+2)) <= ratio <= 1/(1-Fraction(4,K*m)):
                passed.append([a,m])
    return dict(examined=sum(n for _,n in sizes),rowsByOrderExponent=sizes,survivors=passed)
if __name__=='__main__':print(json.dumps(audit()))
