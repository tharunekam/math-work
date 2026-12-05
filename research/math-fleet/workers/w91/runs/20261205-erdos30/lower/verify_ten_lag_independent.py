"""Certify the finite ten-point contradiction with whole-integer Fourier majorants."""
import json
from fractions import Fraction as Q
from math import isqrt

weights = [2,5,7,8,9,9,8,7,5,2]
A = [sum(x*y for x,y in zip(weights,weights[j:])) for j in range(10)] + [0]
H = Q(1,20_000_000)
delta = Q(1,10_000)
e = H + delta
cut = Q(7,12)
t_upper = Q(176,21)
sqrt3_lower = Q(19,11)
assert sqrt3_lower**2 < 3


def transport(j, alpha):
    if j == 1:
        return 2*e
    deficits = [s*alpha for s in range(2,j+1)]
    left = e + sum(cut*d/(Q(s,2)-H) for s,d in enumerate(deficits,2))
    height = (e-alpha)/(cut-Q(1,2)-e)-e
    height += sum(d/(Q(s,2)-cut-H) for s,d in enumerate(deficits,2))
    assert height >= 0
    return 2*(left+(Q(2*j+1,2)-cut)*height)


def upper_energy(alpha, majorants):
    weighted_cost = sum(z*transport(j,alpha) for j,z in enumerate(majorants,1))
    return A[0]-2*sqrt3_lower/t_upper*sum(A[1:])+2*t_upper*weighted_cost


bounds = []
for a,b in zip(A[1:],A[2:]):
    n = a*a+a*b+b*b
    r = isqrt(n)
    bounds.append(r+(r*r < n))
endpoint_scores = [upper_energy(0,bounds), upper_energy(e,bounds)]
assert max(endpoint_scores) < -3
print(json.dumps({'sqrt3_lower':str(sqrt3_lower),'t_upper':str(t_upper),
                  'whole_integer_majorants':bounds,'upper_at_zero':str(endpoint_scores[0]),
                  'upper_at_e':str(endpoint_scores[1]),'largest_upper_decimal':float(max(endpoint_scores))},indent=2))
