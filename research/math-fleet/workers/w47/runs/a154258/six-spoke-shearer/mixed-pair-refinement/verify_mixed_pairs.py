"""Exact independent replay: no sympy or probable-prime calls."""
import json
from math import gcd,isqrt,prod
from pathlib import Path
J=json.loads(Path(__file__).with_name('pair_cert_min.json').read_text()); C={int(p):c for p,c in J['certs'].items()}; verified=set()
def lucas(k,P,Q,n):
 # U_k,U_(k+1),Q^k by independent doubling.
 u,v,z=0,1,1
 for bit in bin(k)[2:]:
  a=u*(2*v-P*u)%n;b=(v*v-Q*u*u)%n;zz=z*z%n
  if bit=='0':u,v,z=a,b,zz
  else:u,v,z=b,(P*b-Q*a)%n,zz*Q%n
 return u

def verify(n):
 if n in verified:return
 c=C[n]; A=B=1
 if n==2:assert not c['minus'] and not c['plus']
 else:
  assert n>2 and n%2
  assert len({r[0] for r in c['minus']})==len(c['minus'])
  assert len({r[0] for r in c['plus']})==len(c['plus'])
  for q,e,a in c['minus']:
   assert 2<=q<n and e>0;verify(q);A*=q**e
   assert (n-1)%q**e==0 and pow(a,n-1,n)==1 and gcd(pow(a,(n-1)//q,n)-1,n)==1
  if c['plus']:
   P,Q=c['P'],c['Q'];assert gcd(2*Q*(P*P-4*Q),n)==1 and lucas(n+1,P,Q,n)==0
   for q,e in c['plus']:
    assert 2<=q<n and e>0;verify(q);B*=q**e
    assert (n+1)%q**e==0 and gcd(lucas((n+1)//q,P,Q,n),n)==1
  assert (n-1)%A==0 and (n+1)%B==0
  g=gcd(A,B);M=A*B//g
  for sign in (-1,1):
   if (sign-1)%g:continue
   v=B//g; t=((sign-1)//g*pow(A//g,-1,v))%v if v>1 else 0
   r=1+A*t
   if r==1:r+=M
   assert r>isqrt(n),(n,A,B,sign,r)
 verified.add(n)
def L(k):
 a,b=2,1
 for _ in range(k):a,b=b,a+b
 return a

def quotient(a,b,m):
 n,d=L(m*a*b)*L(m),L(m*a)*L(m*b);v,r=divmod(n,d);assert r==0;return v
for row in J['rows']:
 a,b=row['S'];m=row['m'];N=quotient(a,b,1)
 if m==3:N,r=divmod(quotient(a,b,3),N);assert r==0
 ps=row['factors'];assert prod(ps)==N and len(set(ps))==row['new']<row['old']
 for p in ps:verify(p)
 print(row['S'],m,row['old'],'->',row['new'])
assert verified==set(C)
print('exact mixed certificates',len(verified),'complete quotient rows',len(J['rows']))
