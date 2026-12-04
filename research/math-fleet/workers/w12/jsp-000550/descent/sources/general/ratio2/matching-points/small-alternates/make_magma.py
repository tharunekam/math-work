"""Generate one bounded direct Magma job for each alternate degree-two model."""
import argparse
import json
from pathlib import Path

here=Path(__file__).resolve().parent
p=argparse.ArgumentParser()
p.add_argument("mask",type=int,choices=(8404992,2277420))
args=p.parse_args()
d=json.loads((here/"models.json").read_text())
model=next(r for r in d["targets"] if r["mask"]==args.mask)
def coeffs(cs):
    return "[\n"+",\n".join("cK("+str(v)+","+str(q)+")" for q,v in cs)+"\n]"
print("""Q := Rationals();
A<u> := PolynomialRing(Q);
K<a> := NumberField(A![-2124,6900,-6280,-14440,49400,-73336,67340,-40540,15240,-2760,4,-20,85,-5,-5,1]);
function cK(v,d)
    return &+[ K!v[i]*a^(i-1) : i in [1..#v] ] / d;
end function;
function quartic(cs)
    M := GenusOneModel(2,[cs[6-i] : i in [1..5]]);
    assert Discriminant(M) ne 0;
    return HyperellipticCurve(M);
end function;""")
print("control :=",coeffs(d["control_at_original_t_8_over_7"])+";")
print("""assert control[1] eq 1;
H0 := quartic(control);
P0 := H0![0,1,1];
time controlpts := RationalPoints(H0 : Bound:=1, DenominatorBound:=1, NPrimes:=24);
assert (P0 in controlpts) or (H0![0,-1,1] in controlpts);
print "KNOWN POINT AT T=72/7 FOUND", #controlpts;""")
print("cs :=",coeffs(model["power_basis_coefficients"])+";")
print('assert &and[IsIntegral(z) : z in cs];')
print("H := quartic(cs);")
print(f'print "ALTERNATE MODEL {args.mask}";')
print("time pts := RationalPoints(H : Bound:=1, DenominatorBound:=2, NPrimes:=40);")
print('print "POINTS",pts;')
