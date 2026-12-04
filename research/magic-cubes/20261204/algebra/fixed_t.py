from reznick_grid import *
for i in [1,2]:
 for j in [7,8]:
  R=s.factor((1-u*u)**3*(C(4)-C(i)-C(j)))
  P=s.Poly(R,u)
  print(i,j,P.degree(),s.factor(P.LC()),s.factor(P.TC()),flush=True)
  disc=s.factor(P.discriminant())
  print('D',disc,flush=True)
