"""Exact quadratic forms and literal graph checks for the revised higher-Vega switch."""
from fractions import Fraction as F
from pathlib import Path
import hashlib
import json
import verify_higher_vega_weight_triangle as physical
from verify_sharp_triangle_rule import a, d, i, k, v, controls, rows


def switch(index, core, regular):
    return (3*(3*index-1)*core+(3*index-2)*regular)/17


def margin(arm, exterior):
    mass, upper = controls(exterior)
    return 3*mass*mass-157*upper[arm]


def main():
    here = Path(__file__).resolve().parent
    for name, expected in [
        ("verify_higher_vega_weight_triangle.py","7a8069e4341a3a5b055a723b3f1dcb945be1386547a9cfb23e1478a7ff215c55"),
        ("verify_sharp_triangle_rule.py","6f3a877f7e28471919d6d1ec3c63eaeed691870282ddf0bcde9e93a7a65869d6"),
    ]:
        assert hashlib.sha256((here/name).read_bytes()).hexdigest() == expected
    threshold = switch(i,a,d)
    forms = {}
    discriminants = {}
    for name, arm, b in [
        ("matching_zero",0,0), ("interval_zero",1,0), ("matching_switch",0,threshold),
        ("interval_switch",1,threshold), ("parity_above_switch",2,threshold+v),
    ]:
        coefficients = rows(2312*margin(arm,b), arm==2)
        forms[name] = coefficients
        A, B, D = coefficients[:3]
        assert min(A+D) >= 0 and min(A[0],D[0]) > 0
        for power in range(3):
            if B[power] < 0:
                assert A[power] > 0
                det = 4*A[power]*D[power]-B[power]**2
                assert det >= 0 and (power > 0 or det > 0)
                discriminants[name+":"+str(power)] = det
        if arm==2:
            assert min(x for r in coefficients[3:] for x in r) >= 0 and coefficients[5][0]>0
    corrections = {}
    for arm, name in enumerate(("matching","interval")):
        value = margin(arm,v)
        coefficient = -value[(0,0,0,2)]
        assert coefficient.denominator == 1 and coefficient > 0
        assert threshold*value == ((threshold-v)*margin(arm,0)+v*margin(arm,threshold)
                                   +coefficient*threshold*v*(threshold-v))
        corrections[name] = int(coefficient)
    # The physical selectors from the original graph routine are unchanged;
    # assign only their quantitative exterior switch.
    original_switch = physical.switch
    physical.switch = switch
    counts = [0,0,0]
    try:
        for index in (3,4,5,6,7,9,12,19,32,47):
            for core,regular in [(0,0),(0,3),(3,0),(1,1),(7,1),(1,8),
                                 (3*index-5,index-1),(3*index-4,index-1),
                                 (3*index-6,index-1)]:
                core,regular=F(core),F(regular)
                b1 = switch(index,core,regular)
                for b in {F(0),F(1),F(17),b1/2,b1,2*b1,b1+F(1,997),
                          max(F(0),b1-F(1,997)),original_switch(index,core,regular)}:
                    if core+b+regular == 0:
                        continue
                    arm = physical.physical(index,core,b,regular)
                    mass,upper = physical.controls(index,core,b,regular)
                    assert 157*upper[arm] < 3*mass*mass
                    counts[arm] += 1
    finally:
        physical.switch=original_switch
    radius=2*(F(1,50)-F(3,157))
    assert radius== F(7,3925)
    result=dict(strict_cost_upper="3/157", total_variation_radius=str(radius),
                threshold="(3*(3*i-1)*a+(3*i-2)*d)/17",
                coefficient_scale="2312*(3*T^2-157*U)", coefficient_order=["a^2","a*d","d^2","a*v","d*v","v^2"],
                coefficients=forms, positive_discriminants=discriminants,
                concavity_corrections=corrections,
                graph_witness_checks=dict(zip(("matching","interval","parity"),counts)))
    print(json.dumps(result,indent=2,sort_keys=True))


if __name__ == "__main__":
    main()
