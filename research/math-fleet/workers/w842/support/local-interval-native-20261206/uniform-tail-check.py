"""Independent integer arithmetic check of uniform-626.md tail inequalities."""
from fractions import Fraction as F
A=F(4**7-3**7,3**7)
R=F(4001,8000)
d=F(6003,1000)
e_lower=F(2718,1000)
x=F(1,3)

def raw(t):
    return 16*A*A*d*R**3/(e_lower*x**4*49*(7-R/t)**2*t)

assert 2*F(618,100)**2*F(43,50)**2<57
assert sum(F(1,__import__('math').factorial(i)) for i in range(7))>e_lower
for a,b in [(F(25,4),F(63,10)),(F(63,10),F(13,2))]:
    delta=1/(4*b)-1/(24*a*a)
    assert delta>0
    assert raw(a)/(1+delta+delta*delta/2)<F(99,100)
assert raw(F(13,2))<F(99,100)
assert (F(100,99))**70>2
assert 27*140**2*30**2<2**29
assert 31**2<2*30**2
# Exact coefficient check of the quadratic used to ensure q>=ceil(25S/4).
# 626(S^2-5S+12)-4-(25S+2)^2 = S^2-3230S+7504.
def slack(S):return 626*((S-2)*(S-3)+6)-4-(25*S+2)**2
assert slack(4096)==4096**2-3230*4096+7504
assert slack(4096)>0
assert slack(4097)-slack(4096)>0
assert slack(4098)-2*slack(4097)+slack(4096)==2
print('Exact rational tail bounds and positive quadratic differences: PASS')
print('Collision expectation < 57; B < 99/100; polynomial base and differences checked.')
