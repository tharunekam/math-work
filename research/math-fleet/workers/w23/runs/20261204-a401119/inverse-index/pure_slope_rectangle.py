"""Test the entire trace/norm rectangle against full monomial powers; small fields only."""
import hashlib, json, math
from collections import Counter
def carry(a,b,p):
 z=0
 while b:
  if b&1:z^=a
  b>>=1;a<<=1
 while z.bit_length()>=p.bit_length():z^=p<<(z.bit_length()-p.bit_length())
 return z
def pw(a,n,f):
 r=1
 while n:
  if n&1:r=f(r,a)
  n>>=1;a=f(a,a)
 return r
def run(m,p):
 q=2**m;Q=q*q;mask=q-1
 table=[[carry(a,b,p) for b in range(q)] for a in range(q)]
 f=lambda a,b:table[a][b]; assert all(len(set(v))==q for v in table[1:])
 square=lambda a:f(a,a);iv=lambda a:pw(a,q-2,f);rt=lambda a:pw(a,q//2,f)
 def tr(a):
  s=0
  for _ in range(m):s^=a;a=square(a)
  assert s in (0,1);return s
 eta=next(x for x in range(1,q) if tr(x)==1)
 def L(x,y):
  a,b=x&mask,x>>m;c,d=y&mask,y>>m;h=f(b,d)
  return (f(a,c)^f(eta,h))^((f(a,d)^f(b,c)^h)<<m)
 def N(x):
  a,b=x&mask,x>>m
  return square(a)^f(a,b)^f(eta,square(b))
 rec=[]
 for k in range(1,m):
  j=m-k;sig=lambda a:pw(a,2**k,f)
  al=((1+2**k)*pow(2,-1,q-1))%(q-1);e=(1-(q+1)*al)%(Q-1)
  # Pure output rotation exactly as in the proof.
  d=next(x for x in range(q-2,Q,q-1) if (x+2**j)%(q+1)==0)
  assert d*q*2**(2*m-j)%(Q-1)==e
  images=[pw(x,e,L) for x in range(Q)];ddt=Counter(images[x]^images[x^1] for x in range(Q))
  if any(x for x in images if not isinstance(x,int)):raise AssertionError
  pred=Counter();rect={}
  for a in range(1,q):
   if tr(a):continue
   u=iv(sig(a));l=0;v=a
   for _ in range(k):l^=v;v=square(v)
   for z in range(1,q):
    if tr(iv(z))!=1:continue
    assert f(a,z)!=1
    norm=f(u^z,u^sig(z))
    trace2=f(f(square(z),square(1^l)),f(f(u,u^sig(z)),iv(1^f(a,z))))
    rect[a,z]=(norm,trace2)
    if trace2:pred[norm,trace2]+=1
  got={}
  for x in range(Q):
   t=x>>m
   if t in (0,1):continue
   if x!=min(x,x^1,x^t,x^t^1):continue
   A=N(x);C=N(x^1);a=f(rt(f(A,C)),iv(A^C));z=f(1^A^C,iv(rt(f(A,C))))
   assert (a,z) not in got
   y=images[x]^images[x^1];got[a,z]=N(y),square(y>>m)
  assert got==rect and len(got)==q*(q-2)//4
  for b in range(q,Q):
   assert ddt[b]==2*pred[N(b),square(b>>m)]
  rec.append(dict(m=m,k=k,j=j,normalized_exponent=d,rotation=e,all_inputs=Q,rectangle_points=len(rect),nonbase_output_max=max((ddt[b] for b in range(q,Q)),default=0),global_max=max(ddt.values()),output_multiplicity_histogram=sorted(Counter(ddt[b] for b in range(q,Q)).items())))
 return rec
r=sum((run(m,p) for m,p in [(3,11),(4,19),(5,37),(6,67),(7,131)]),[])
print(json.dumps(dict(schema="pure-slope-nonbase-rectangle-v1",checks=r,parameter_pairs=sum(t['rectangle_points'] for t in r),full_power_derivatives=sum(t['all_inputs'] for t in r)),indent=2))
