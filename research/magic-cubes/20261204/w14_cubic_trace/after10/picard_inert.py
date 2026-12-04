"""Quadratic-field point counts on the four marked Picard CM exceptions."""
from fractions import Fraction as Q
def count(p,j):
    if p in (2,3) or j.denominator%p==0:return None
    mark=j.numerator*pow(j.denominator,-1,p)%p
    if mark in (0,1):return None
    a,b=2,pow(1-mark,-1,p)
    n=next(r for r in range(2,p) if pow(r,(p-1)//2,p)==p-1)
    def mul(x,y):
        k,l=x;m,t=y
        return ((k*m+n*l*t)%p,(k*t+l*m)%p)
    def plus(x,y):return ((x[0]+y[0])%p,(x[1]+y[1])%p)
    points=[(u,v) for u in range(p) for v in range(p)]
    cubes={mul(mul(z,z),z) for z in points}
    cnt=1
    for x in points:
        sq=mul(x,x)
        h=plus(plus(mul(sq,sq),mul((a,0),sq)),(b,0))
        cnt+=1 if h==(0,0) else 3*int(h in cubes)
    return cnt
if __name__=='__main__':
 for j in [Q(256,135),Q(135,256),Q(-48384,15625),Q(-15625,48384)]:
    for p in (5,11,17,23,29,41,47,53,59,71,83,89):
        n=count(p,j)
        if n is not None:print(j,p,n,'max',p*p+6*p+1)
        if n is not None and n!=p*p+6*p+1:break
