"""Rational constants in the unconditional finite rectangle for a violating zero."""
from fractions import Fraction as F
from intervals import I,PI,L,SCALE
import json
from pathlib import Path

def main():
    eps=F(1,100000);T=64;n=45;t=F(23,2)
    assert (L/4).monotone('exp').hi < 19*SCALE
    assert (I(eps)*L).monotone('exp').hi < I(F(1001,1000)).lo
    assert PI.lo>3*SCALE and PI.hi<I(F(22,7)).lo
    # cosh(L/4)<10, cosh(eps L)<1.001 and 1-pi²/(L²T²)>.99.
    assert 1-F(22,7)**2/(t*T)**2>F(99,100)
    assert 8*F(22,7)**2*100/(t**3*F(99,100)**2)<6
    assert t**3*F(1001,1000)/3<510 and t/8<F(3,2)
    disc=2**64*5**50*509**18
    assert I(disc).monotone('ln').hi<238*SCALE
    dweight=210;tail=F(6*dweight,T*T)*(1+F(4,T*T));near=dweight*(4+T*T)*510*eps**2
    margin=F(json.loads((Path(__file__).parent/'explicit.json').read_text())['certified_margin'])
    assert tail+near<margin
    print(json.dumps({'T':T,'minimum_absolute_height':'1/8','minimum_displacement_to_right':'1/100000','high_zero_tail_upper':str(tail),'low_near_line_error_upper':str(near),'combined_error_upper':str(tail+near),'verified_margin_lower':str(margin)},indent=2))
if __name__=='__main__':main()
