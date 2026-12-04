"""Cross the two generic sextic sections with the two old opposite-axis sections."""
from fractions import Fraction as F
from itertools import product, combinations
from math import gcd,lcm
from sympy import primerange
from picard_corner_search import point,roots,add,mul,neg,filter_core,verify

def basis(t):
    a,b=(3*t**3-1)/2,(3*t**3+1)/2
    c,e=(1-9*t**3)/(6*t),(1+9*t**3)/(6*t)
    d=(27*t**6+1)/4
    assert b**3-a**3==e**3-c**3==d
    return d,point(a,b),point(c,e)
def integer_roots(rows):
    den=lcm(*(v.denominator for row in rows for v in row))
    integers=[int(v*den) for row in rows for v in row]
    common=gcd(*integers)
    return [v//common for v in integers]
def search():
    t=F(1,4);d,P,Q=basis(t)
    rs=[roots(add(mul(i,P),mul(j,Q)),d) for i,j in [(-1,-1),(0,1),(1,-1)]]
    print('t=1/4 primitive 3-by-2',integer_roots(rs),flush=True)
    params=sorted({F(a,b) for a in range(1,8) for b in range(1,8) if gcd(a,b)==1 and 3*a*a>=b*b})
    primes=[p for p in primerange(97,2500) if p%3==1][:72]
    cap=8
    count=[0,0,0,0]
    for t in params:
        d,P,Q=basis(t);rows=[]
        for i,j in [(1,0),(0,1),(1,1),(1,-1),(2,1),(2,-1),(1,2),(1,-2)]:
            T=add(mul(i,P),mul(j,Q));r=roots(T,d)
            if r is None:continue
            if max(r)<0:T=neg(T);r=(-r[1],-r[0]);i,j=-i,-j
            if min(r)>0:rows.append(((i,j),T,r))
        for a,b in combinations(rows,2):
            if len(set(a[2]+b[2]))<4:continue
            hits=filter_core(d,P,Q,a,b,cap,primes)
            exact=verify(d,P,Q,a,b,hits)
            count[0]+=1;count[1]+=((2*cap+1)**2-3)**2;count[2]+=len(hits);count[3]+=len(exact)
            if exact:print('CANDIDATE',t,exact,flush=True)
    print('positive parameters',len(params),'cap',cap,'cores coefficient_pairs local_survivors exact',*count,flush=True)
if __name__=='__main__':search()
