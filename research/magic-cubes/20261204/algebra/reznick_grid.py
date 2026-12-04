import sympy as s
u,t=s.symbols('u t')
# coefficients contain one scale factor lambda for even-index forms whose cube is u.
F=[None,(1-2*u)+3*(1+2*u)*t*t,(2-u)-3*(2+u)*t*t,(1+u)+6*u*t+3*(1-u)*t*t,-(1+u)-6*t+3*(1-u)*t*t,(1+u)-6*u*t+3*(1-u)*t*t,-(1+u)+6*t+3*(1-u)*t*t,-(2*(2*u+u**3)*(1-3*t*t)+(1+5*u*u)*(1+3*t*t))/(1-u*u),(2*(1+2*u*u)*(1-3*t*t)+(5*u+u**3)*(1+3*t*t))/(1-u*u)]
def C(i): return F[i]**3*(1 if i%2 else u)
assert s.factor(C(3)+C(4)-C(1)-C(2))==0
assert s.factor(C(4)-C(5)-C(7)-C(8))==0
if __name__=='__main__':
 for i in [1,2]:
  for j in [7,8]:
   R=s.factor((1-u*u)**3*(C(4)-C(i)-C(j)))
   P=s.Poly(R,t)
   print(i,j,P.degree(),s.factor(P.LC()),s.factor(P.TC()),s.factor(P.discriminant()))
