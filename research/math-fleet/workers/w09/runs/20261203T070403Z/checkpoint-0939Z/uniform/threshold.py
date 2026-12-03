from pathlib import Path
import sys
from math import factorial
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'search'))
from h2_coefficients import evaluate_h2
from fractions import Fraction
from functools import lru_cache

@lru_cache(None)
def ratio(n,m):
    levels=[];degrees=[]
    for j,k in enumerate(m):
        if j==0 or k:
            levels.append(1);degrees.append(k)
        else:
            levels[-1]+=1
    res=evaluate_h2(levels,degrees)
    return Fraction(n**(2*n-2)*res['rhs_common_scaled_coefficient'],(1<<n)*res['common_denominator']*res['lhs_integer_coefficient'])

def enum(n,r):
    if n==1:yield (r,);return
    for i in range(r+1):
        for m in enum(n-1,r-i):yield (i,)+m

if __name__=='__main__':
    for n in map(int,sys.argv[1:]):
        worst=(Fraction(),None)
        neg=0
        for m in enum(n,2*n-2):
            if m[0]==sum(m):continue
            first=next(i for i in range(1,n) if m[i])
            prev=list(m);prev[first]-=1;prev[0]+=1
            a,b=ratio(n,m),ratio(n,tuple(prev))
            if b<a:
                neg+=1
                worst=min(worst,(b-a,m))
        print(n,neg,worst,flush=True)
