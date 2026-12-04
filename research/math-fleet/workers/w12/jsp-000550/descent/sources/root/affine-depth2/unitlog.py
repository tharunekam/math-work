"""Unramified 37-adic logs of two global norm-one units in the pole field, modulo scalars."""
import json,math
from itertools import combinations
import sympy as s
t=s.symbols('t');p=37;R=p*p
U=[[-1,0,1,1,0],[-1,1,0,0,0]]
def mul(a,b,m):
 x=[0]*5
 for i,u in enumerate(a):
  for j,v in enumerate(b):x[(i+j)%5]+=u*v*(2 if i+j>=5 else 1)
 return [v%m for v in x]
def power(a,e,m):
 b=[1,0,0,0,0]
 while e:
  if e%2:b=mul(a,b,m)
  a=mul(a,a,m);e//=2
 return b
n=p**4-1
v=[];outputs=[]
for a in U:
 f=sum(x*t**i for i,x in enumerate(a));assert s.resultant(t**5-2,f,t)==1
 b=power(a,n,R);b[0]-=1;assert all(x%p==0 for x in b)
 q=[x//p*pow(n,-1,p)%p for x in b]
 assert q[0]==0 # trace vanishes, basis 1,a,...,a^4
 v.append(q[1:]);outputs.append(dict(element=str(f),norm=1,log_divided_by_37_mod37=q))
minor=next((i,j,(v[0][i]*v[1][j]-v[0][j]*v[1][i])%p)for i,j in combinations(range(4),2) if (v[0][i]*v[1][j]-v[0][j]*v[1][i])%p)
ann=[]
for k in set(range(4))-set(minor[:2]):
 i,j,d=minor;row=[0]*4;row[k]=1;row[i]=(-v[0][k]*v[1][j]+v[1][k]*v[0][j])*pow(d,-1,p)%p;row[j]=(-v[0][i]*v[1][k]+v[1][i]*v[0][k])*pow(d,-1,p)%p
 assert all(sum(a*b for a,b in zip(row,c))%p==0 for c in v)
 ann.append(row)
assert s.factor_list(t**5-2,modulus=p)[0]==1
print(json.dumps(dict(prime=p,residue_degrees=sorted(len(g.all_coeffs())-1 for g,m in s.factor_list(s.Poly(t**5-2,t,modulus=p))[1]),exponent=n,units=outputs,independent_minor_index_zero_based=minor,
  two_mod37_annihilating_rows=ann,ordinary_unit_log_rank=2,full_Jregulator_computed=False),indent=2))
