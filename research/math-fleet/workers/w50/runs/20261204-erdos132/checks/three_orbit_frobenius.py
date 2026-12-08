"""Exact characteristic-three coefficient-matrix replay (requires sympy)."""
import sympy as S
import json
from itertools import combinations
x,y,u,v,e1,e2,e3=S.symbols('x y u v e1 e2 e3')
V=(x,y,u,v,e1,e2,e3)
def mod3(p): return S.Poly(p,*V,modulus=3).as_expr()
q=(x-u)*(y-v)
P=S.Poly(q**3-e1*q**2+e2*q-e3,x,y,u,v)
B=[(i,j) for i in range(3) for j in range(3)]+[(0,3),(3,0),(3,3)]
M=S.Matrix([[mod3(P.coeff_monomial(x**i*y**j*u**k*v**l)) for k,l in B] for i,j in B])
assert mod3(sum(M[i,j]*x**a*y**b*u**c*v**d for i,(a,b) in enumerate(B) for j,(c,d) in enumerate(B))-P.as_expr())==0
# Replace x^3 y^3 by x^3 y^3-e1*x^2*y^2 and delete x^2 y^2.
C=M.minor_submatrix(8,8)
B11=[x**a*y**b for i,(a,b) in enumerate(B) if i!=8]
B11[-1]-=e1*x*x*y*y
D11=[z.subs({x:u,y:v},simultaneous=True) for z in B11]
assert mod3(sum(C[i,j]*B11[i]*D11[j] for i in range(11) for j in range(11))-P.as_expr())==0
blocks=[[0,4,10],[1,3,5,7],[2,6],[8,9]]
assert all(C[i,j]==0 for a,b in combinations(blocks,2) for i in a for j in b)
block_dets=[S.factor(C.extract(b,b).det()) for b in blocks]
assert block_dets==[e1,e1**4,-e1**2,-1]
assert S.factor(C.det())==e1**7
# e1=0, combine xy term with x^3 y^3.
B6=[1,x,y,x**3,y**3,x**3*y**3+e2*x*y]
C6=S.Matrix([[-e3,0,0,0,0,1],[0,0,-e2,0,0,0],[0,-e2,0,0,0,0],[0,0,0,0,-1,0],[0,0,0,-1,0,0],[1,0,0,0,0,0]])
D6=[S.sympify(z).subs({x:u,y:v},simultaneous=True) for z in B6]
assert mod3(sum(C6[i,j]*B6[i]*D6[j] for i in range(6) for j in range(6))-P.as_expr().subs(e1,0))==0
assert S.factor(C6.det())==-e2**2
print(json.dumps({'scope':'exact symbolic coefficient identities mod 3','monomial_basis_initial':12,'compressed_basis':11,'compressed_zero_sum_basis':6,'block_determinants':[str(d) for d in block_dets],'determinant':str(S.factor(C.det())),'zero_sum_determinant':str(S.factor(C6.det()))},indent=2))
