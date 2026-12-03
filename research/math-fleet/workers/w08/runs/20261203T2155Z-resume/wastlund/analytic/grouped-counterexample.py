"""Independent certificate via the tilted binomial-observable recurrence."""
from fractions import Fraction as Q
from math import factorial
import sympy as s

y = s.symbols("y")


def binomial_derivative(m, i_mark, j_mark, scalar_harmonic=False):
    # G and H are the transform and its first x-derivative at x=0.
    previous = {0: (s.Integer(1),s.Integer(0))}
    for i in range(1, j_mark+1):
        row = {}
        horizon = m-i
        mark = j_mark-i if scalar_harmonic else int(i<=i_mark)
        for d in range(i,-1,-1):
            mult = horizon+d
            l,dl = previous.get(d,(0,0))
            b,db = previous.get(d-1,(0,0))
            a,da = row.get(d+1,(0,0))
            # The scaled binomial-observable recurrence at tilt y+x*mark.
            denom = mult-d*y
            g = s.cancel((mult*l+b+(d+1)*mult*y*a)/denom)
            h = s.cancel((mult*dl+db+(d+1)*mult*(mark*a+y*da)+d*mark*g)/denom)
            row[d]=(g,h)
        previous=row
    g,h=previous[0]
    return s.factor(g),s.factor(h/g)


if __name__=="__main__":
    mgf, ratio=binomial_derivative(7,3,6)
    poly=s.Poly(s.fraction(ratio)[0],y)
    den=s.Poly(s.fraction(ratio)[1],y)
    assert s.cancel(mgf - s.prod((1+s.Integer(j))/(1+j*(1-y)) for j in range(1,7)))==0
    coeff=[]
    for r in range(15):
        coeff.append(s.cancel((poly.nth(r)-sum(den.nth(a)*coeff[r-a] for a in range(1,r+1))) / den.nth(0)))
    print("F(0,y) =",mgf)
    print("d_x log F(0,y) =",ratio)
    print("[y^13] =",coeff[13])
    print("[y^14] =",coeff[14])
    print("kappa(Z3,Z6 repeated 14) =",factorial(14)*coeff[14])
    assert coeff[14]==s.Rational(-160262761971231322912755737,68122318582951682301000000000000000)

    _, scalar = binomial_derivative(7,0,6,scalar_harmonic=True)
    expected=(5/(128*(5*y-7))-189/(64*(3*y-5))-5/(y-2)-1155/(128*(y-3)))
    assert s.cancel(scalar-expected)==0
    print("d_v log E exp(y*nC) at v=0, divided by y =",s.apart(scalar,y))
    def c(r):
        return (-Q(5,128*7)*Q(5,7)**r+Q(189,64*5)*Q(3,5)**r
                +Q(5,2)*Q(1,2)**r+Q(1155,128*3)*Q(1,3)**r)
    assert all(c(r)>0 for r in range(27)) and c(27)<0
    print("[y^27] of the displayed divided derivative =",c(27))
