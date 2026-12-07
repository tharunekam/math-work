"""Rational verification of the unique-active physical neighborhood policy."""
import itertools
import json
from fractions import Fraction as F


def main():
    tested=0
    for i,j,k in itertools.product(range(11),repeat=3):
        a=F(3,5)+F(9*i,500)
        p=F(69,100)+F(3*j,200)
        q=F(69,100)+F(3*k,200)
        if q>p:
            continue
        R=3-a-p-q
        z=1-a-(p-q)/2
        assert 0<=z<=R
        B=2*p+(1-a)*q-p*p/2-2*p*q+q*q/2
        assert B==R*p-(p-q)*z
        assert 2-p-2*q<0 and 1-a-2*p+q<0
        D=max(0,a-(p+q)/2)
        assert B+R*D <= F(3519,5000)
        tested+=1
    assert F(69,100)*(3-F(3,5)-2*F(69,100))==F(3519,5000)
    assert F(39,50)*F(21,25)==F(819,1250)<F(3519,5000)
    assert F(3519,5000)/36 == F(391,20000) < F(1,50)
    print(json.dumps({'physical_scaled_rectangle':{'6T':['3/5','39/50'],'6v<=6u':['69/100','21/25']},
        'strict_energy_bound':'391/20000','margin_to_one_fiftieth':'9/20000',
        'rational_witness_grid':tested}, indent=2, sort_keys=True))


if __name__=='__main__':
    main()
