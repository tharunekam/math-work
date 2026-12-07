"""Exact positive 24th-moment envelope for alternating modular run matrices."""
from fractions import Fraction
from math import comb, log, sqrt
import json

degree = 24
denominator = 1535
x = Fraction(1, denominator)
# S_j(x)=sum_{k>=1} k^j x^(k+1).  For j>=1 use the Eulerian polynomial.
moments=[x*x/(1-x)]
eulerian=[1]
for j in range(1, degree+1):
    if j>1:
        earlier=eulerian
        eulerian=[(i+1)*(earlier[i] if i<len(earlier) else 0)
                  +(j-i)*(earlier[i-1] if i>0 else 0) for i in range(j)]
    moments.append(x*x*sum(c*x**i for i,c in enumerate(eulerian))/(1-x)**(j+1))
matrix=[[comb(degree-j,i)*moments[degree-j-i] if i<=degree-j else 0
         for i in range(degree+1)] for j in range(degree+1)]
# Construct a rational positive vector using integer-rounded power iteration.
# Only the subsequent exact coordinatewise strict inequalities are trusted.
scale=10**38
weights=[scale]*(degree+1)
for _ in range(180):
    nxt=[sum(a*b for a,b in zip(row,weights)) for row in matrix]
    weights=[max(1,int(scale*y/nxt[0])) for y in nxt]
quotients=[sum(a*b for a,b in zip(row,weights))/w for row,w in zip(matrix,weights)]
qmax=max(quotients)
assert min(weights)>0 and qmax<Fraction(9999,10000)
print(json.dumps({'moment':degree,'generatingFunctionArgument':'1/1535',
      'positiveIntegerSupersolution':weights,'provedStrictNormBound':'9999/10000',
      'largestActualRatio':float(qmax)},indent=2))
