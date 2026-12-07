from fractions import Fraction as Q
import json

t0=Q(1,80000); t=306*t0
alpha=Q(2,5)+7*t0
rho=Q(2,5)-11*t0
assert rho-Q(17,50)>Q(1,17) and t<Q(1,250)
assert alpha/(1-t)<Q(17,42) and rho>Q(347,882) and rho*(2-t)>Q(17,25)
A=Q(205,1000);D=Q(13,20000)
assert Q(1,5)+t+21*t0<A and 9*t0+Q(7,50)*t<D
assert Q(8,25)-t>Q(316,1000) and Q(26,1000)**2>D
assert A+4*Q(26,1000)<Q(316,1000)
assert Q(316,1000)-A-D/Q(33,1000)>Q(9,100)
assert Q(316,1000)-A-D/Q(9,100)>A/2
assert (Q(1,10)-20*t0-Q(1,16))**2>9*11*t0
assert Q(1,10)-20*t0>Q(1,16)
assert (Q(1,10)-20*t0)**2>16*11*t0
assert 5*(Q(1,5)+20*t0)/(Q(1,10)-40*t0)<11
c=Q(1,100000); u0=Q(49,200)
lam=(Q(1,3)-u0)/(Q(4,3)-u0)
assert lam<Q(1,10) and 7*(Q(1,30)+Q(1,200))<Q(27,100)
assert Q(127,100)*c<Q(1,70000)
def I(u):return ((Q(2,5)-u/15)**2+max(Q(0),(16*u-1)/15)**2/3)/8
assert max(I(Q(1,16)),I(u0))<Q(1,50)-2*c
assert Q(1,150)-Q(1,16*1800)>Q(1,152)
assert (Q(39,100)**2+(304*c)**2/3)/8<Q(1,50)-c and 304*c<Q(39,100)-Q(1,3)
assert c+2025*c*c<t0 and Q(1,3)-135*c>Q(8,25) and Q(1,3)>Q(3,10)+206*t0
print(json.dumps(dict(index_threshold='8/25',index_deficit=str(t0),core_mass_loss=str(t),
                      completed_density_floor=str(rho),cyclic_deficit=str(c),
                      deleted_boundary_mass=str(2025*c*c)),sort_keys=True))
