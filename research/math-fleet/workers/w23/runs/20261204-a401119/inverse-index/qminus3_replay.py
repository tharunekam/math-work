#!/usr/bin/env python3
"""Independent slow verifier; work over F2[Y]/(Y^41+Y^3+1)[W]/(W^2+W+1).
No search, no machine-specific intrinsics, and no precomputed logs."""
import json,math
m=41;q=2**m;mod=q+9;mask=q-1
def binary_rem(a,b):
 while a.bit_length()>=b.bit_length(): a ^= b<<(a.bit_length()-b.bit_length())
 return a
def binary_gcd(a,b):
 while b:a,b=b,binary_rem(a,b)
 return a
def base(a,b):
 c=0
 while b:
  if b&1:c^=a
  a<<=1;b>>=1
 return binary_rem(c,mod)
def power(a,n,M):
 o=1
 while n:
  if n&1:o=M(o,a)
  a=M(a,a);n>>=1
 return o
assert all(m%i for i in range(2,math.isqrt(m)+1))
assert power(2,q,base)==2 and binary_gcd(2**2^2,mod)==1
def E(x,y):
 a,b,c,d=x&mask,x>>m,y&mask,y>>m
 return (base(a,c)^base(b,d)) ^ ((base(a,d)^base(b,c)^base(b,d))<<m)
def pair(z):return [z&mask,z>>m]
def pack(a,b):return a^(b<<m)
w=q
assert E(w,w)^w==1 and power(w,q,E)==w^1
def normalize(p):
 while p and not p[-1]:p.pop()
 return p
def add(p,r):return normalize([(p[i] if i<len(p) else 0)^(r[i] if i<len(r) else 0) for i in range(max(len(p),len(r)))])
def mul(p,r):
 if not p or not r:return []
 t=[0]*(len(p)+len(r)-1)
 for i,v in enumerate(p):
  for j,u in enumerate(r):
   if v and u:t[i+j]^=E(v,u)
 return normalize(t)
def sq(p):return mul(p,p)
def cube(p):return mul(p,sq(p))
def divrem(p,r):
 assert r;i=power(r[-1],q*q-2,E);quo=[0]*max(0,len(p)-len(r)+1);p=p.copy()
 while len(p)>=len(r):
  k=len(p)-len(r);c=E(p[-1],i);quo[k]=c
  for j,v in enumerate(r):p[j+k]^=E(v,c)
  normalize(p)
 return normalize(quo),p
def xgcd(a,b):
 u,v,U,V=[1],[],[],[1]
 while b:
  h,t=divrem(a,b)
  a,b,u,U,v,V=b,t,U,add(u,mul(h,U)),V,add(v,mul(h,V))
 inv=[power(a[-1],q*q-2,E)]
 return mul(a,inv),mul(u,inv),mul(v,inv)
def evaluate(p,x):
 z=0
 for v in reversed(p):z=E(z,x)^v
 return z
X=[0,1];one=[1];b=pack(1657143728874,851520884063);c=power(b,q,E)
assert b not in (0,1) and c not in (0,1) and b!=c
p=add(sq(X),X);s=add(p,one);n=add(mul([b],cube(p)),cube(X));P=mul(n,add(n,s))
F=add(add(mul([c],cube(P)),cube(mul(n,s))),mul(mul(X,sq(sq(s))),add(P,sq(s))))
D=normalize([F[i] if i%2 else 0 for i in range(1,len(F))])
G,A,B=xgcd(F,D);assert len(F)==37 and G==[1] and add(mul(A,F),mul(B,D))==[1]
xs=[pack(a,b) for a,b in [(292094012340,483271059188),(283324260366,826956946911),(580751830104,1866557985761)]]
xs=[z^h for z in xs for h in (0,1)]
assert len(set(xs))==6 and not(set(xs)&{0,1})
outputs=[power(z,q-3,E)^power(z^1,q-3,E) for z in xs]
assert outputs==[b]*6
for z in [0,1]+xs:
 assert evaluate(F,z)==0
 assert E(evaluate(s,z),power(z,q,E))==evaluate(n,z)
# Every descended root has S(x)*x^q=N_b(x). A degree-eight gcd plus eight known
# distinct roots proves the exact witness fiber contains exactly six ordered inputs.
xp=X
for _ in range(m):xp=divrem(sq(xp),F)[1]
G2,_,_=xgcd(F,add(mul(s,xp),n));assert len(G2)==9
assert all(evaluate(G2,z)==0 for z in [0,1]+xs)
print(json.dumps(dict(base_modulus_hex=hex(mod),m=m,q=q,tower="W^2+W+1",b=pair(b),b_conjugate=pair(c),inputs=[pair(z) for z in xs],outputs=[pair(z) for z in outputs],eliminant_degree=len(F)-1,physical_geometric_degree=34,descended_gcd_degree=8,physical_rational_fiber=6,bezout_encoding="coefficients in ascending degree; each [a,b] means a+b*W in the given polynomial basis",F=[pair(z) for z in F],Fprime=[pair(z) for z in D],A=[pair(z) for z in A],B=[pair(z) for z in B],identity="A*F+B*Fprime=1"),indent=2))
