"""Exact rational split tests for fifteen printed MacLeod–Alvarado quartics."""
from fractions import Fraction
from math import isqrt
from pathlib import Path
import json

# Alvarado, Arithmetic progressions on quartic elliptic curves, pp. 5-6.
# Four MacLeod rows, seven rows after B=-A-2, four after B=2A+1.
CURVES = [
    (-17,3130,8551),(2002,-226820,18168514),(3026,-222836,3709234),(34255,-1436006,447963175),
    (2753,-728770,59217921),(627,-87870,3312859),(3689,-88994,4312441),
    (-143644199,26117509014,-24973534431),(-15015,2758974,25050025),
    (506363,-1726486,740805923),(-2219,378494,19089469),
    (1012726,-3452972,1481611846),(-308503,53324830,72961849),
    (-31730,4968916,68267950),(-18750709,5055585994,16925811919)]
def sq(x):
    f=Fraction(x)
    if f<0:return False
    return isqrt(f.numerator)**2==f.numerator and isqrt(f.denominator)**2==f.denominator
def run():
    rows=[]
    for a,b,c in CURVES:
        delta=b*b-4*a*c
        vals=[a*x**4+b*x*x+c for x in range(1,14,2)]
        scaled=[sq(Fraction(v,vals[0])) for v in vals]
        rows.append(dict(abc=[a,b,c],quadratic_discriminant=delta,ac=a*c,
                     quotient_full_two=sq(delta),dual_full_two=sq(a*c),
                     displayed_squares=[sq(v) for v in vals],same_squareclass=scaled))
    print('full split',[(r['abc'],r['quotient_full_two'],r['dual_full_two'])for r in rows if r['quotient_full_two']or r['dual_full_two']])
    print('same class fail',[(r['abc'],r['same_squareclass'])for r in rows if not all(r['same_squareclass'])])
    print('display scale not1',[(r['abc'],r['displayed_squares'])for r in rows if not all(r['displayed_squares'])])
    (Path(__file__).parent/'quotients.json').write_text(json.dumps(rows,indent=2)+'\n')
if __name__=='__main__':run()
