"""Independent checks for the 1,210-height conditional corridor estimate."""
from fractions import Fraction as F
from itertools import combinations
from math import comb
from pathlib import Path
import json,runpy,tempfile

root=Path(__file__).resolve().parent.parent
for width in range(1,12):
    budget=1 if width<=3 else 2 if width<=7 else 3
    U=1<<width
    masks=[v for v in range(U) if v.bit_count()<=budget]
    covered={(a-b)%U for a in masks for b in masks}
    assert len(covered)==U

for res in range(3):
    h=3*500+res
    l=(11*h-36)//3
    blocks,rem=divmod(l,11)
    cost=3*blocks+(1 if rem<=3 else 2 if rem<=7 else 3)+1
    assert rem==(10,2,6)[res] and cost==h-2
for rem in range(3):
    for k in (0,1,20):
        q=2+3*k+rem
        assert 3*(11*k+1+rem)>=11*q-35

x,y=F(859184,10**6),F(161820,10**6)
t=x/(1-x);rho=t*y
assert 0<x<1 and t>1 and 0<rho<1
assert (1<<1000)*x**4567>=1 and (1<<12000)*y**4567>=1
assert F(712,16)**4567 >= 2**25000 and F(237,20)**1000<2**3567
assert 14**28 < (1<<21)*3**6*11**22
assert 3567*14 > 16567*3
# The arithmetic-geometric series in j is t/(t-1)^2,
# and summing rho^h from H adds 1/(1-rho).
H=1210
cost=712*t*rho**H/((1-x)*(t-1)**2*(1-rho))
assert cost < F(18868,10**6)
# Component-by-component ratios of the dense envelope per height.
r=F(15,16)
assert r**6>=F(1,2) and r**8>=F(1,2) and r>=F(1,4)
assert 2*F(27,32)**8<=r**8
N=1200
denseE=F(16896,2**(N//6))+16*2**(N//8)*F(27,32)**N+F(2,2**(N//8))+F(2,2**(2*N))
# sum 2 (N+i) r^i by two exact geometric sums
dense=2*(N/(1-r)+r/(1-r)**2)*denseE
assert dense == (32*N+480)*denseE
# 2^(1-3h) <= 2^(-h-1), hence each overhead <=2^-h.
# The exact height-weighted geometric sum is 2^(1-N)*(N+1).
extra=F(20*(N+1),2**N)
assert dense+extra < F(3,10**38)
assert cost+dense+extra < F(19,1000)
with tempfile.TemporaryDirectory(prefix='joint-budget-check-') as temp:
    src=root/'algebra/verify_joint_budget.py'
    p=Path(temp)/src.name
    p.write_bytes(src.read_bytes())
    runpy.run_path(str(p),run_name='__main__')
    assert (Path(temp)/'joint-budget-receipt.json').read_bytes()==(root/'algebra/joint-budget-receipt.json').read_bytes()
print('All residue tables, exact endpoint parameters, room charges and source receipt verified.')
