"""Exact integer-root isolation for all possible positive integral torsion inputs."""
from collections import Counter
from fractions import Fraction as F
from math import comb, isqrt
import json

# Polynomials have ascending coefficients. All arithmetic in this module is integral.
def poly(x):
    return x if isinstance(x,P) else P([x])

class P(tuple):
    def __new__(cls,values):
        x=list(values)
        while len(x)>1 and x[-1]==0: x.pop()
        return super().__new__(cls,x)
    def __add__(self,that):
        that=poly(that)
        return P([(self[i] if i<len(self) else 0)+(that[i] if i<len(that) else 0) for i in range(max(len(self),len(that)))])
    __radd__=__add__
    def __neg__(self):return P([-n for n in self])
    def __sub__(self,that):return self+-poly(that)
    def __rsub__(self,that):return poly(that)+-self
    def __mul__(self,that):
        that=poly(that);a=[0]*(len(self)+len(that)-1)
        for i,s in enumerate(self):
            for j,t in enumerate(that):a[i+j]+=s*t
        return P(a)
    __rmul__=__mul__
    def __pow__(self,n):
        res=P([1])
        for _ in range(n):res=res*self
        return res
    def val(self,x):
        y=0
        for a in reversed(self):y=y*x+a
        return y
    def shift(self,t):
        return [sum(comb(j,i)*self[j]*t**(j-i) for j in range(i,len(self))) for i in range(len(self))]

def equations(a,b,x):
    c=P([0,1]); A=a*b*c;B=a*b+(a+b)*c;C=a+b+c
    f=A*x**3+B*x*x+C*x+1
    N=A**2*x**4-2*A*C*x*x-8*A*x+C**2-4*B
    D=4*A*f
    p6=3*A**2*N**4+4*A*B*N**3*D+6*A*C*N**2*D**2+12*A*N*D**3+(4*B-C**2)*D**4
    yield '6',p6
    for name,i,j,k in [('8a',a,b,c),('8b',b,a,c),('8c',c,a,b)]:
        yield name,A*N**2+2*j*k*N*D+(j+k-i)*D**2

def all_integer_roots(p,first):
    assert any(p),'an identically vanishing specialization requires separate treatment'
    def one_sign(seq):return min(seq)>=0 or max(seq)<=0
    cap=first
    while True:
        s=p.shift(cap)
        if s[0] and one_sign(s):break
        cap*=2
    roots=[];stats=Counter()
    def search(lo,hi):
        if lo>hi:return
        coeff=p.shift(lo);width=hi-lo
        lower=upper=coeff[0]
        for j in range(1,len(coeff)):
            term=coeff[j]*width**j
            lower+=min(0,term);upper+=max(0,term)
        if lower>0 or upper<0:
            stats['enclosures']+=1
            return
        if width<=8:
            stats['evaluations']+=width+1
            roots.extend(q for q in range(lo,hi+1) if p.val(q)==0)
        else:
            mid=(lo+hi)//2
            search(lo,mid);search(mid+1,hi)
    search(first,cap-1)
    return sorted(roots),cap,stats

def cases():
    for a in range(1,7):
        for b in range(a+1,100):
            for x in range(1,5):
                z=F(x)-F(1,a)-F(2,b)
                if z>0 and a*b*z*z>=16:continue
                yield a,b,x

def check_order(a,b,c,x):
    mul=a*b*c;B=a*b+a*c+b*c;C=a+b+c
    n=(a*x+1)*(b*x+1)*(c*x+1); y=isqrt(n)
    if y*y!=n:return None
    # Monic model U=abc*x, V=abc*y, a2=B, a4=abc*C, a6=(abc)^2.
    P0=F(mul*x),F(mul*y)
    def add(P,Q):
        if P is None:return Q
        if Q is None:return P
        u,v=P;r,s=Q
        if u==r and v==-s:return None
        slope=(3*u*u+2*B*u+mul*C)/(2*v) if P==Q else (v-s)/(u-r)
        w=slope*slope-B-u-r
        return w,slope*(u-w)-v
    point=None
    for k in range(1,9):
        point=add(point,P0)
        if point is None:return k
    return 0

def main():
    out=[];solutions=[];hist=Counter();n=0;largest=0
    for a,b,x in cases():
        n+=1
        for order,p in equations(a,b,x):
            roots,cap,stats=all_integer_roots(p,b+1);largest=max(largest,cap)
            hist.update(stats);hist['polynomials']+=1
            if roots:
                out.append([a,b,x,order,roots])
                for c in roots:
                    o=check_order(a,b,c,x)
                    if o:
                        assert o==int(order[0]),(a,b,c,x,order,o)
                        solutions.append([a,b,c,x,o])
    print(json.dumps({'abx_cases':n,'statistics':dict(hist),'largest_tail_start':largest,'unfiltered_integer_roots':out,'torsion_solutions':solutions},indent=2))
if __name__=='__main__':main()
