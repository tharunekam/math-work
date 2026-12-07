"""Check progressions, real slices and exact combinatorial margins for ten switch families."""
from fractions import Fraction as F
import json

ell = 101
A = [(2+i) % ell for i in range(10)]
C = [(-1+10*i) % ell for i in range(10)]
P = [((a+c)*pow(30,-1,ell))%ell for a,c in zip(A,C)]
B = [(a-10*p)%ell for a,p in zip(A,P)]
for cls in (P,A,B,C):
    assert len(set(cls)) == 10 and 0 not in cls
assert {(a+c)%ell for a in A for c in C} == set(range(1,ell))
assert all((30*p-a)%ell == c for p,a,c in zip(P,A,C))
allowed = [sum(q not in (0,t) and q not in C and (t-q)%ell not in A
               for q in range(ell)) for t in range(1,ell)]
assert min(allowed) >= 80
# The three-summand bound counts edges intersecting one chosen recipient triple.
p0,p1,a0,a1 = F(58,1000),F(65,1000),F(95,100),F(1)
U,V = p1-p0,a1-a0
b = [a0-10*p1,a1-10*p0]
c = [30*p0-a1,30*p1-a0]
assert b == [F(3,10), F(21,50)] and c == [F(37,50),F(1)]
relative = [U/V, min(U,V/10)/V, min(U,V/30)/V]
upper = [F(146,1000),F(106,1000),F(40,1000)]
assert all(l<h for l,h in zip(relative,upper))
assert F(96,100)>3*sum(upper)
assert F(804,1000) < F(min(allowed),99) and F(804,1000)>2*F(401,1000)
matched = 10*U/400
delta = F(11,6)*matched
slope = F(11,25)+F(2,5)*delta
assert F(11,10)+delta<19*p0 and slope == F(264077,600000)
print(json.dumps({
    "prime":ell, "payer":P, "a":A, "b":B, "c":C,
    "minimum_allowed_main_residues":min(allowed), "unrestricted_main_residues":99,
    "secondary_recipient_max_over_payer_mean":list(map(str,relative)),
    "secondary_trimmed_caps":list(map(str,upper)),
    "secondary_link_matching_factor":str(F(96,100)/sum(upper)),
    "secondary_matched_payer_coefficient":str(matched),
    "endpoint_delta":str(delta),"restricted_liminf":str(slope)
},indent=2))
