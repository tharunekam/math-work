"""Build the exact integral Newton recurrence for the tilted ninth-square numerator."""
from fractions import Fraction as F
from math import comb,lcm
import sys
from review_square_orders import reconstruct
L=int(sys.argv[1])
P,_,poles=reconstruct(9)
d=len(P)-1
A=[sum(P[j]*comb(j,i)*(-L)**(j-i)*(L+1)**i for j in range(i,d+1))
   for i in range(d+1)]
A=[c/A[0] for c in A]
alpha=[(L+1)*x/(1+L*x) for x in poles]
B=lcm(*(a.denominator for a in A),*(r.denominator for r in alpha))
nA=[c*B**j for j,c in enumerate(A)]
npoles=[B*r for r in alpha]
assert all(int(v)==v for v in nA+npoles)
print(d,len(alpha),B,L)
print(*(int(v) for v in nA))
print(*(int(v) for v in npoles))
