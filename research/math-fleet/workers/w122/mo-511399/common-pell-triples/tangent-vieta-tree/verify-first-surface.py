from sympy.polys.fields import field
from sympy import QQ
K,u=field('u',QQ);B=u+1;C=u**2;bc=B*C;p=C*(B-1);q=B*(C-1);roots=[K.zero,p,q]
def add(P,Q):
 if P==None:return Q
 if Q==None:return P
 x,y=P;v,w=Q
 if x==v:
  if y==-w:return None
  l=(3*x*x-2*(p+q)*x+p*q)/(2*y)
 else:l=(w-y)/(v-x)
 z=l*l+p+q-x-v
 return z,l*(x-z)-y
P=(bc,bc);tors=[None]+[(e,K.zero) for e in roots]
expected=[['-1'],['0','u - 2'],['(u - 3)/4'],[]]
for n in range(4):
 R=None
 for i in range(n):R=add(R,P)
 values=[]
 for T in tors:
  S=add(R,T)
  if S is None:continue
  yy=K(S[0]/bc-1)
  if yy.denom.degree()==0:values.append(str(yy))
 assert values==expected[n],(n,values)
 print(n,values,flush=True)
for q0 in (5,11,13,17,19,23,31):
 if (343*384*41)%q0==0:continue
 s=1
 for x in range(q0):
  r=x*(x-343)*(x-384)%q0
  s+=sum(1 for y in range(q0) if y*y%q0==r)
 assert s=={5:8,11:16,13:12,17:20,19:16,23:32,31:28}[q0]
 print('F',q0,s)
