"""Known k=3 case as a positive substochastic spectral realization.

The symbolic check uses the archived original array recurrence directly,
independently of the spectral agent's quotient matrix implementation.
"""
from pathlib import Path
import json
import sympy as s

m, n, u, z = s.symbols('m n u z')
k = 3
R = m*n/k
L = {(0, 0): s.Integer(1)}
denominator = s.Integer(1)
for i in range(1, k+1):
    h = n-k+i
    for j in range(i):
        alpha = R*(i-j)/((m-j)*h)
        denominator *= 1-alpha*u
        rhs = L.get((i-1,j), 0)+(m-j)*L.get((i-1,j-1),0)
        rhs += (m-j)*(i-j+1)*R*u*L.get((i,j-1),0)/h
        L[i,j] = s.cancel(rhs/(m-j-(i-j)*R*u/h))
    L[i,i] = s.cancel(L[i-1,i-1]+R*u*L[i,i-1]/h)

numerator = s.cancel(L[k,k]*denominator)
p = s.cancel(z**3*numerator.subs(u,1/z))
x, y = 1/(m-1), 1/(n-1)
T = s.Matrix([[s.Rational(1,3), 2*x/3, 0],
              [0, s.Rational(2,3), y/3],
              [s.Rational(1,3), 0, (1+x+y)/3]])
expected = (z-s.Rational(1,3))*(z-s.Rational(2,3))*(z-(1+x+y)/3)-2*x*y/27
assert s.cancel(p-expected)==0
assert s.cancel((z*s.eye(3)-T).det()-expected)==0
result={"status":"PASS_EXACT_SYMBOLIC_IDENTITIES",
        "scope":"Known k=3 theorem; a positive realization clue, not the all-k conjecture.",
        "direct_ghost_recurrence_matches_cycle_determinant":True,
        "matrix":[[str(T[i,j]) for j in range(3)] for i in range(3)],
        "row_sums":[str(s.factor(sum(T[i,j] for j in range(3)))) for i in range(3)],
        "domain":"m,n>=3 implies 0<x,y<=1/2; all entries nonnegative and all row sums<=1."}
Path(__file__).with_name('three-state-realization-receipt.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result))
