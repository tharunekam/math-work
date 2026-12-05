"""Verify the Fermat support inequalities over the rationals."""
import sympy as sp

f,r,y=sp.symbols("f r y")
l0=(2*f+1)/(3*(f**2-1))
lr=2*f/(3*(f-1)*(r-1))
lr1=f*(f+2)/(3*(f**2-1)*(r-1))
surplus=lambda loss: f/(f-1)*(1/f-l0-loss)-1/(8*f*r-1)
denom=3*(f-1)**2*(f+1)*(r-1)*(8*f*r-1)
num=sp.cancel(surplus(lr)*denom)
def shifted(expr, bound, base):
    return sp.Poly(expr.subs(r,bound).subs(f,base+y).expand(),y).all_coeffs()
assert shifted(num,2*f+11,5)==[90,2048,15362,42420,27800]
assert shifted(num,2*f+7,17)==[26,1676,39454,398312,1431740]
rn,rd=sp.fraction(sp.factor(surplus(lr1).subs(r,f+5)))
assert shifted(rn,0,17)==[5,315,7033,63813,182274]
assert sp.Poly(rd.subs(f,17+y).expand(),y).all_coeffs() and all(v>0 for v in sp.Poly(rd.subs(f,17+y).expand(),y).all_coeffs())
assert sp.cancel(surplus(0).subs(r,1)-f*(5*f**2-6*f-20)/(3*(f-1)**2*(f+1)*(8*f-1)))==0
print("Verified four rational identities, the sharpened denominator and positive coefficients.")
