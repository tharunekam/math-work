"""Certify every real scale by exact rational breakpoints and the periodic tail."""
from fractions import Fraction as F
from pathlib import Path
import json

spec=json.loads(Path(__file__).with_name('optimized-schedules.json').read_text())
sigma=F(2567,1000)
eta=F(433,1000)
low,high=2/sigma,1/eta
def weight(t):
    return max(F(0),min(sigma*t-2,1-eta*t))

for target,cert in enumerate(spec,1):
    rho,a,*header=map(F,cert['params'])
    assert 0<rho<1 and a>0 and all(x>0 for x in header)
    zmax=1/(a*rho**cert['cutoff_j'])
    assert zmax==F(cert['upper_z']) and min(a,*header)*rho*zmax>=high
    scales=header.copy()
    x=a
    while x*zmax>low:
        scales.append(x)
        x*=rho
    assert scales==list(map(F,cert['finite_scales']))
    knots={F(1),zmax}
    knots.update(y/x for x in scales for y in (low,F(1),high) if 1<y/x<zmax)
    values=[(z,sum(weight(x*z) for x in scales)) for z in sorted(knots)]
    assert values==[tuple(map(F,v)) for v in cert['knots']]
    minimum=min(v for z,v in values)
    cost=F(1067,200)*(sum(header)+a/(1-rho))
    assert minimum==F(cert['minimum']) and minimum>target+F(9,10000)
    assert cost==F(cert['cost']) and cost<([F(22790091,1000000),F(45208153,1000000)][target-1])
    print(target,len(knots),float(minimum),float(cost))
