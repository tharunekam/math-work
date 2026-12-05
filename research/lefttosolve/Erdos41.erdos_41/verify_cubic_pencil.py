from fractions import Fraction as F
from math import gcd,lcm


def add(P,Q,s,t):
    if P is None: return Q
    if Q is None: return P
    x,y=P
    z,w=Q
    if x==z and y==-w: return None
    if P==Q:
        m=F(3*x*x+2*s*s*x+8*s*t,2*y)
    else: m=(w-y)/(z-x)
    new_x=m*m-s*s-x-z
    return new_x,-y+m*(x-new_x)


def normalized_triples(B,D,L=90):
    prime=next(l for l in (5,7,11,13,17,19) if D%l)
    def pick(r,n):
        return next(x for x in range(n, n+prime*D+1) if (x-B)%D==0 and x%prime==r)
    d1=pick(1,1);d2=pick(1,d1+1);d3=pick(2,1)
    p,q,r=d1+d2,d1+d3,d2+d3
    s=p+q+r;t=p*q*r
    Q=(F(-4*q*r),F(4*q*r*(q-r)))
    N=add(Q,Q,s,t)
    assert N[0].denominator%prime==0
    R=None
    rows=set()
    for j in range(1,L+1):
        R=add(R,Q,s,t)
        x,y=R
        assert y*y==x**3+(s*x+4*t)**2
        if not x: continue
        pp=-4*t/x
        qq=(s-pp-y/x)/2
        rr=s-pp-qq
        a=tuple(sorted(F(s,2)-v for v in (pp,qq,rr)))
        if min(a)<=0: continue
        if any(gcd(h.denominator,D)>1 or (h.numerator-B*h.denominator)%D!=0 for h in a): continue
        assert sum(a)==F(s,2) and sum(a_i**3 for a_i in a)==F(s,2)**3-3*t
        rows.add(a)
        if len(rows)>=3: break
    assert len(rows)>=2
    den=lcm(*(a.denominator for row in rows for a in row))
    M=den*((pow(den,-1,D)%D) or D)
    n=[tuple((M*a-B)/D for a in row) for row in rows]
    assert all(x.denominator==1 and x>=0 for row in n for x in row)
    assert len(set(map(sum,n)))==1
    P=lambda x:D*x**3+3*B*x**2+17*x+31
    assert len({sum(map(P,row)) for row in n})==1
    return len(rows),j

if __name__=='__main__':
    for B,D in [(0,1),(1,2),(-1,3),(2,3)]:
        count,j=normalized_triples(B,D)
        print(f'shift={B}/{D}: {count} distinct exact simultaneous integer triples by multiple {j}')
