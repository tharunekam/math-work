"""Raw rational bases and explicit small positive strips for the remaining pure twists."""
from fractions import Fraction as F
from itertools import combinations,product
from math import gcd
from picard_corner_search import point,roots,add,mul
from pure_sextic_search import integer_roots

def iso(P,c):
    x,y=P
    return x+4*c/x**2,y*(1-8*c/x**3)
def model(r,t):
    t=F(t);s=F(1,4) if r==-1 else F(2)
    f=r*t**6+1;D=s*f
    if r==-1:
        A=point((t*t+t-1)/2,(1+t-t*t)/2)
        B=iso((-f,t**3*f),f*f)
    else:
        A=(12*f,864*t**3*f) if r==432 else iso((-4*f,864*t**3*f),64*f*f)
        beta=F(1,6) if r==432 else F(-1,18)
        R=(36*beta**2*f/t**4,108*D*(f+1)/(f-1))
        c=11664*D**2
        assert R[1]**2==R[0]**3+c
        x,y=iso(R,c)
        B=x/9,y/27
    assert all(y*y==x**3-432*D*D for x,y in [A,B])
    return D,A,B
def run():
    for r in [-1,432,-11664]:
        best=None
        for den in range(1,8):
            for num in range(1,8):
                t=F(num,den)
                if gcd(num,den)!=1 or r*t**6+1==0:continue
                d,P,Q=model(r,t)
                pts=[]
                for a,b in product(range(-2,3),repeat=2):
                    if not a and not b:continue
                    T=add(mul(a,P),mul(b,Q));u=roots(T,d)
                    if u and min(u)>0:pts.append(((a,b),u))
                for comb in combinations(pts,3):
                    vals=integer_roots([q[1] for q in comb])
                    if len(set(vals))!=6:continue
                    v=(max(vals),t,tuple(q[0] for q in comb),vals)
                    if best is None or v<best:best=v
        print('r',r,'smallest primitive strip among test parameters',best)
if __name__=='__main__':run()
