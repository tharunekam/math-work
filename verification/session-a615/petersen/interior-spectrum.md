# Interior spectrum diagnostic

Session `sess-20261210-0059-a615`. This is a failed route to excluding
the connected case. The following formal polynomial passes the numerical
tests below. It makes no claim of realizability by a graph.

Put C = BBᵀ − 3I, D = J + 5I − C². Away from the all-ones direction,
the distance eigenvalue for an eigenvalue x of C is 5 − x².
A connected four-regular graph on 35 vertices has a simple eigenvalue 4
and no eigenvalue −4. Hence all nonprincipal eigenvalues x would satisfy
1 < |x| < 3 and B would be nonsingular.

For the point graph consider the hypothetical characteristic polynomial

    (x − 6)(x − 2)²(x + 2)⁶(x² − 8)³(x² − 6)⁴
          (x² − 5)²(x² − 2)²(x² − x − 4)².

Its degree is 35. Its nonprincipal roots all satisfy the strict bounds.
It gives det(C + 3I) = 914457600 = 30240². Both characteristic
derivatives at the respective degrees are divisible by 35.
The mixed traces and individual moments are as follows.

| k | tr(Cᵏ) | tr(Dᵏ) | tr(CDᵏ) |
| --- | ---: | ---: | ---: |
| 0 | 35 | 35 | 0 |
| 1 | 0 | 0 | 0 |
| 2 | 210 | 140 | 80 |
| 3 | 210 | 36 | 304 |
| 4 | 2310 | 1180 | 1424 |
| 5 | 7850 | 740 | 5744 |
| 6 | 53094 | 11996 | 23760 |

This satisfies the order-35 moments through degree four, has 40 total
collinear pairs among distant neighborhoods, and predicts six triangles
in D. The proposed full bipartite spectrum consists of the roots
±√(3+x) with multiplicities. It predicts no cycles through length nine
and 260, 342, 1032, 3936, 14292 cycles at lengths 10 through 18.
Both C and D pass the nonnegative integral primitive closed nonbacktracking
walk tests through length 18 as well.

The exact calculation below uses SymPy. For a d-regular graph the
polynomials T₀ = 2, T₁ = x and Tₙ = xTₙ₋₁ − (d−1)Tₙ₋₂ give the
power sums of the two roots of t²−xt+(d−1). The extra ±1 terms for the
nonbacktracking matrix contribute N(d−2) on even powers. Removing
repetitions and dividing by 2n gives counts up to rotation and reversal.

```python
import sympy as sp
x=sp.Symbol('x')
p=(x-6)*(x+2)**4*(x**2-x-4)**2*(x**2-2)**2*(x**2-4)**2*(x**2-5)**2*(x**2-6)**4*(x**2-8)**3
print(sp.degree(p), p.subs(x,-3),sp.factor(p))
roots=sp.roots(p,x)
d={r:(4 if r==6 else 5-r*r) for r in roots}
for k in range(9):
 print('k',k,'trC**k',sp.simplify(sum(r**k*f for r,f in roots.items())),'trD**k',sp.simplify(sum(d[r]**k*f for r,f in roots.items())),'trCD**k',sp.simplify(sum(r*d[r]**k*f for r,f in roots.items())))
print('C tree',sp.diff(p,x).subs(x,6)/35,'D tree',sp.simplify(sp.prod((4-d[r])**f for r,f in roots.items() if r!=6)/35))
import math
K=18
for name,dg,vals,N in [('D',4,[(d[r],f) for r,f in roots.items()],35),('C',6,list(roots.items()),35),('G',3,[(s*sp.sqrt(3+r),f) for r,f in roots.items() for s in [-1,1]],70)]:
 T=[2,x];M={}
 for n in range(1,K+1):
  if n>=2:T.append(sp.expand(x*T[-1]-(dg-1)*T[-2]))
  b=sp.simplify(sum(T[n].subs(x,r)*f for r,f in vals)+N*(dg-2)*(n%2==0))
  h=b-sum(M[t]*2*t for t in range(1,n) if n%t==0)
  M[n]=h/(2*n)
 print(name,M)

```

Any contradiction based on spectral moments needs additional inputs
beyond these tests. The calculation does not imply that an interior
spectrum can be realized by a valid incidence matrix.
