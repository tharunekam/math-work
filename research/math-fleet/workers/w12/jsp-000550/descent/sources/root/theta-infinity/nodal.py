"""Generalized Jacobian of the coefficient-two nodal fiber at 509 via normalized Miller functions."""
from pathlib import Path
import json,collections
p=509;r=260;co=127**2;inv=lambda a:pow(a%p,-1,p);sq={i*i%p:i for i in range(p)}
def val(f,x):return sum(a*pow(x,i,p)for i,a in enumerate(f))%p
def divroot(f,r):
 q=[0]*(len(f)-1)
 for j in reversed(range(len(q))):q[j]=(f[j+1]+(q[j+1]if j+1<len(q)else 0)*r)%p
 assert f[0]%p==(-r*q[0])%p
 return q
D=[36,32,0,-100,0,32,9];g=divroot(divroot(D,r),r);a,b,c,d,q2=g;q=3;assert q*q==q2
E=[(q*q*b*b+a*d*d-4*q*q*a*c)%p,(b*d-4*q*q*a)%p,c,1];f=lambda x:val(E,x)
def phi(t,w):
 # (t,w) on w²=g(t); t=None means infinity, w leading signed coefficient.
 if t is None:
  assert w in [3,-3]
  if w==3:return None
  x=(d*d*inv(4*q*q)-c)%p;y=(-d*x-2*q*q*b)*inv(2*q)%p
 elif t%p==0:x=2*q*w%p;y=(q*b+d*w)%p
 else:
  u=inv(t);v=w*u*u%p;x=(2*q*(v+q)+d*u)*inv(u*u)%p;y=((x*x-4*q*q*a)*u-d*x-2*q*q*b)*inv(2*q)%p
 assert y*y%p==f(x);return x,y
N=[phi(r,s*sq[val(g,r)]) for s in [1,-1]];assert N[0]!=N[1]
def vertical(U,x):
 X,Y=U
 if X!=x:return (X-x)%p
 return 1 if Y else inv(3*X*X+2*c*X+E[1])
def line(U,A,m):
 X,Y=U;h=(Y-A[1]-m*(X-A[0]))%p
 if h:return h
 if not Y:return 1
 t=(3*X*X+2*c*X+E[1])*inv(2*Y)%p
 h=(t-m)%p
 if h:return h
 v=(3*X+c-t*t)*inv(2*Y)%p
 if v:return v
 return inv(2*Y)
def plus(a1,b1):
 A,ta=a1;B,tb=b1;t=ta*tb%p
 if A is None:return B,t
 if B is None:return A,t
 x,y=A;u,v=B
 if x==u and (y+v)%p==0:return None,t*vertical(N[0],x)*inv(vertical(N[1],x))%p
 m=((v-y)*inv(u-x) if x!=u else (3*x*x+2*c*x+E[1])*inv(2*y))%p
 w=(m*m-c-x-u)%p;P=(w,(m*(x-w)-y)%p)
 evals=[line(Z,A,m)*inv(vertical(Z,w))%p for Z in N]
 return P,t*evals[0]*inv(evals[1])%p
zero=None,1
def mul(P,n):
 Z=zero
 while n:
  if n&1:Z=plus(Z,P)
  n>>=1
  if n:P=plus(P,P)
 return Z
def point(t,z):
 if t==p:return phi(None,3 if z%p==3 else -3),1
 assert t!=r and z*z%p==val(D,t)
 return phi(t,z*inv(t-r)%p),1
gs=[point(t,z)for t,z in [(-1,9),(1,3),(2,30),(p,-3)]];G=[mul(g,co)for g in gs]
order=lambda g:next(k for k in [1,2,4,8,16]if mul(g,k)==zero)
orders=[order(g)for g in G]
ellcount=1+sum(1+(0 if f(x)==0 else 1 if f(x)in sq else -1)for x in range(p))
assert ellcount==508 and (p-1)*ellcount==16*co
basis=next((g for g in G if order(g)==16),None)
if basis is None:
 for x in range(p):
  if f(x)in sq:
   b0=mul(((x,sq[f(x)]),1),co)
   if order(b0)==16:basis=b0;break
assert basis is not None
mp={mul(basis,i):i for i in range(16)};assert len(mp)==16;inds=[mp[g]for g in G]
center=lambda x:x*(x*x-1)*(x*x-4)%p
rows={(p,3),(p,p-3),(2,-30%p)}
F=collections.defaultdict(list)
for y in range(p):F[center(y)].append(y)
for x in range(1,p):
 for y in F[2*center(x)%p]:
  t=y*inv(x)%p;z=(2*(t**5-2)*x*x-5*(t**3-2))%p;rows.add((t,z))
assert (val(D,r)==0 and sum(k*r**i for i,k in enumerate(D))//p%p==193)
tables=[(t,z,mp[mul(point(t,z),co)]%8)for t,z in sorted(rows)if t!=r]
ct=[[2,0,1,2],[2,0,1,6]];wanted=[sum(a*b for a,b in zip(s,inds))%8 for s in ct]
control=(8*inv(7)%p,-822*inv(343)%p);assert next(j for t,z,j in tables if (t,z)==control)==wanted[1]
assert sum(1+int(val(g,t)!=0) for t in range(p) if val(g,t)in sq)+2==ellcount
P=Path(__file__).resolve().parent
(P/'nodal-data.json').write_text(json.dumps(tables,separators=(',',':'))+'\n')
print(json.dumps(dict(prime=p,root=r,normalization_quartic=g,normalization_elliptic=E,elliptic_order=ellcount,split_torus_order=p-1,sylow_order=len(mp),generator_orders=orders,generator_indices=inds,required_two_residues=wanted,available_direction_counts=[sum(x[2]==j for x in tables)for j in wanted],overlap_correct=True,original_solved=False),indent=2))
