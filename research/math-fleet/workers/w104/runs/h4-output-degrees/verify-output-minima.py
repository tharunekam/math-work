"""Independent bounded gcd verification of the minimum conjugacy degree."""
from pathlib import Path
import json,runpy
from math import lcm
from orbit_certificates import irreducibles,polynomial_gcd,remainder
work=Path(__file__).resolve().parent
u=runpy.run_path(str(work/'gf4-output-periods.py'))
v=runpy.run_path(str(work/'verify-gcd.py'))
D=v['differential']; comp=v['compose_mod'];square=u['square'];unit_at=u['unit_at']

def raw_compose(h,d):
    # Evaluate indirectly with a safely larger power-of-X modulus.
    deg=(h.bit_length()-1)*(d.bit_length()-1)
    return comp(h,d,1<<(1+deg))

def nondefective(d,r,h):
    # If some odd-or-even irreducible input degree s>4r individually suffices,
    # its least even inclusion is at most 2 deg(h∘D). If only s<=4r occurs,
    # all contributing degrees are among r,2r,3r,4r, whose LCM divides 12r.
    f=raw_compose(h,D(d));top=max(2*(f.bit_length()-1),12*r)
    xp=2
    for n in range(1,top+1):
        xp=remainder(square(xp),f)
        if n%2==0 and n%r==0 and unit_at(d,n):
            assert polynomial_gcd(xp^2,f).bit_length()-1<=4*r,(d,r,h,n)
    return top

data=json.loads((work/'min-output-degree.json').read_text())
checks=0
for a in data:
    if 'minimum_output_degree' not in a:continue
    d=a['exponent'];r=a['minimum_output_degree'];h=int(a['witness_polynomial'],16);n=a['witness_degree']
    f=raw_compose(h,D(d))
    xp=2
    for _ in range(n):xp=remainder(square(xp),f)
    gd=polynomial_gcd(xp^2,f).bit_length()-1
    assert gd>4*r and gd%r==0 and unit_at(d,n),(d,h,n)
    for t in range(2,r):
        if not unit_at(d,lcm(2,t)):continue
        for other in irreducibles(t):
            nondefective(d,t,other)
            checks+=1
    print(d,r,n,gd//r,flush=True)
print('independent impossibility checks',checks)
