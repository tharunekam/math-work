from fractions import Fraction as F
from math import gcd, lcm, isqrt
from bisect import bisect_left, bisect_right
from sympy import divisors

ROWS=[
 ("4489/80586529",[(134,8977),(188,191)]),
 ("1089/766348489",[(846,6479),(1026,1457)]),
 ("1369/1684363681",[(1274,2255),(1540,1599)]),
 ("1024/4190209",[(64,2047),(89,92)]),
 ("155236/302853203041",[(1420,7751),(1633,2696)]),
 ("1/2304324",[(1520,29601),(2024,2295)]),
 ("49/6365529",[(369,1682),(406,783)]),
 ("1681/12936105169",[(2925,8749),(3365,4901)]),
 ("1181569/5584416480769",[(2174,2363137),(3073,3076)]),
 ("44521/226076475625",[(2255,60515),(2299,11375)]),
 ("16/61512649",[(2024,7905),(2300,3751)]),
]

def square_root(a):
    n,d=isqrt(a.numerator),isqrt(a.denominator)
    return F(n,d) if n*n==a.numerator and d*d==a.denominator else None

def origins(p,q,z):
    n,d=z.numerator,z.denominator
    if p*n<=q*q*d:return False,[]
    bs=divisors(n-p*d)
    candidates=[]
    for h in divisors(n):
        if h<=q*d or gcd(h,d)!=1:continue
        for B in bs[bisect_right(bs,h*(q-p)//q):bisect_left(bs,h)]:
            if (h-B)%(p*d):continue
            j=(h-B)//(p*d);k=d*j
            if gcd(h,k)!=1:continue
            C=h-q*k
            if C<=0 or (n-q*d)%C:continue
            step=lcm(h,B,C);top=j*n-h
            if top>0 and top%step==0:
                candidates.append((h,k,step))
    return True,candidates

def quotient(e,indices):
    new=4*e/(1+e)**2
    p,q=new.numerator,new.denominator
    marks=[]
    for k in indices:
        A=e*k*k
        Z=p*(A+1)**2/(4*A)
        above,possible=origins(p,q,Z)
        assert not possible
        marks.append((Z,above))
    return new,marks

def run():
    crosses=[]
    for s,pairs in ROWS:
        d=F(s);e=square_root(d)
        assert e is not None and square_root(e) is None
        for u,v in pairs:
            assert d==F(u*u+v*v-1,u*u*v*v)
            h=isqrt(u*u+v*v-1)
            assert h*h==u*u+v*v-1
            new,marks=quotient(e,[F(u),F(v)])
            squares=[F((u*h+v)**2,4*h*u*v),F((v*h+u)**2,4*h*u*v)]
            assert all(square_root(sq) is None for sq in squares)
            assert new==(sum(squares)-1)/(squares[0]*squares[1])
            assert [m[0] for m in marks]==[new.numerator*k for k in squares]
            crosses.extend([s for _,passed in marks if passed])
    assert crosses==[ROWS[i][0] for i in (0,3,8,9)]
    u,v=338,57121
    d=F(13,239)**4
    assert d==F(u*u+v*v-1,u*u*v*v)
    assert max(u,v)<=1/d
    e=square_root(d)
    new,marks=quotient(e,[F(u),F(v)])
    assert new==F(9653449,820536025)
    lifted=[square_root(z/new.numerator) for z,_ in marks]
    assert lifted==[F(19364357,2100332),F(4826725,3107)]
    assert [z for z,yes in marks if yes]==[F(23297274225625)]
    other,third=quotient(square_root(new),lifted)
    assert other==F(89000015,252047376)
    assert [z for z,yes in third if yes]==[F(18780869663231938600464,3224536225)]
    assert square_root(1-d) is None and square_root(other) is None
    assert square_root(1-new) is not None and square_root(1-other) is not None
    print("Verified all 44 census abscissas, the unique nondegenerate fourth power and all three vertices.")
if __name__=='__main__':run()
