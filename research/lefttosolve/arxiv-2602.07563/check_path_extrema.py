"""Check the two path-extremum formulas with exact dynamic programming."""
from fractions import Fraction as F
from functools import lru_cache
import json

def original(k,m,n,x):
    def weight(i,d):
        a=F(m*n*(i-d),k*(n-k+i)*(m-d))
        return a/(1-x*a)
    @lru_cache(None)
    def dp(i,d):
        if i>k:return (0,0)
        choices=[dp(i+1,d)]
        if d<i:choices.append(dp(i,d+1))
        w=weight(i,d)
        return w+min(v[0] for v in choices),w+max(v[1] for v in choices)
    low=sum(weight(i,i-1) for i in range(1,k+1))
    high=sum(weight(i,0) for i in range(1,k+1))+sum(weight(k,d) for d in range(1,k))
    assert dp(1,0)==(low,high)

def residual(k,m):
    g=m-k
    @lru_cache(None)
    def high(s,h):
        if s==0:return F(0)
        choices=[high(s-1,j) for j in range(h+2)] if s>1 else [F(0)]
        if h:choices.append(high(s,h-1))
        return F(m*h,s*(m-s-h))+max(choices)
    B=sum(F(m*(k-s),g*s) for s in range(2,k))+sum(F(m*(k-1-e),g+e) for e in range(k-1))
    assert high(k,0)==B

if __name__=='__main__':
    a=b=0
    for k in range(2,22):
        for m in (k+1,k+2,2*k+1):
            residual(k,m);b+=1
            for n in (k+1,k+4,3*k):
                for x in (F(-1),F(1,2),F(15,16)):
                    original(k,m,n,x);a+=1
    print(json.dumps({'original_extremum_pairs_checked':a,'residual_maxima_checked':b,'ranks':[2,21]},indent=2))
