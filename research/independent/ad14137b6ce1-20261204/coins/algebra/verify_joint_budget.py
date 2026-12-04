"""Exact rational bounds for the unconditional arithmetic in JOINT_BUDGET.md."""
from fractions import Fraction as F
from pathlib import Path
import json

x=F(859184,10**6)
y=F(161820,10**6)
assert 2**1000*x**4567 > 1 and 2**12000*y**4567 > 1
assert (F(712,16))**4567 > 2**25000
assert (F(237,20))**1000 < 2**3567
assert 14**28 < 2**21 * 3**6 * 11**22
assert 2*F(27,32)**8 < F(15,16)**8
assert F(15,16)**6 > F(1,2) and F(15,16)**8 > F(1,2)
t=x/(1-x)
rho=t*y
H=1210
pressure=712*t*rho**H/((1-x)*(t-1)**2*(1-rho))
N=1200
def dense_at(n):
    assert n%24==0
    return (F(16896,1<< (n//6)) + 16*(1<<(n//8))*F(27,32)**n
            + F(2,1<<(n//8)) + F(2,1<<(2*n)))
dense=(32*N+480)*dense_at(N)
pressure_extra=40*(2*N+1)*F(1,1<<N)
assert dense+pressure+pressure_extra < F(19,1000)
regional=(32*216+480)*dense_at(216)
assert regional < F(4,1000)
out={'scope':'conditional large-height room arithmetic, no root conclusion',
     'first_high_height':H,'base_room_sufficient':'49/50',
     'certified_high_height_room_increment':'19/1000',
     'pressure_estimate_decimal':float(pressure),
     'dense_and_other_terms_decimal':float(dense+pressure_extra),
     'dense_all_stage_bound_from_216_decimal':float(regional)}
Path(__file__).with_name('joint-budget-receipt.json').write_text(json.dumps(out,indent=2)+'\n')
print(out)
