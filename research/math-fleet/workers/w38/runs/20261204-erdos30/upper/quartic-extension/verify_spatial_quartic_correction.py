from fractions import Fraction as F
from itertools import combinations
import json, random

def ap(T):
 a,b,c=sorted(T); return a+c==2*b

def bad(Q):
 a,b,c,d=sorted(Q)
 return a+d==b+c or any(ap(T) for T in combinations(Q,3))

raw_checks=[]
rng=random.Random(48958430)
for n in [8,10,12,14]:
 pairs=list(combinations(range(n),2))
 for case in range(4):
  v=[0]*n
  for c in [0,1]:
   sites=list(range(c,n,2)); rng.shuffle(sites)
   for a,b in zip(sites[::2],sites[1::2]):
    v[a]=1;v[b]=-1
  f={e:rng.randrange(-3,4) for e in pairs}
  q=sum(f[a,b]*v[a]*v[b] for a,b in pairs)
  fv=[sum(f[tuple(sorted((i,j)))]*v[j] for j in range(n) if j!=i) for i in range(n)]
  rhs=q*q-sum(v[i]**2*fv[i]**2 for i in range(n))+sum(f[a,b]**2*v[a]**2*v[b]**2 for a,b in pairs)
  lhs=0; hm={}
  for a,b,c,d in combinations(range(n),4):
   h=v[a]*v[b]*v[c]*v[d]
   lhs+=2*h*(f[a,b]*f[c,d]+f[a,c]*f[b,d]+f[a,d]*f[b,c])
   hm[a,b,c,d]=0 if bad((a,b,c,d)) else h
  assert lhs==rhs
  maximum=0
  for T in combinations(range(n),3):
   for color in [0,1]:
    margin=sum(hm[tuple(sorted(T+(x,)))] for x in range(color,n,2) if x not in T)
    if ap(T): assert margin==0
    else: assert abs(margin)<=15
    maximum=max(maximum,abs(margin))
  raw_checks.append(dict(n=n,case=case,raw_quadratic_identity="exact",maximum_masked_color_margin=maximum))

# Exact cyclotomic arithmetic for n a power of two:
# Q[z]/(z^(n/2)+1), with z = exp(2 pi i/n).
def check_frame(n,ks):
 d=n//2
 zero=()
 def norm(items):
  out={}
  for e,c in items:
   e%=n
   if e>=d:e-=d;c=-c
   if c:out[e]=out.get(e,F(0))+c
  return tuple(sorted((e,c) for e,c in out.items() if c))
 def rat(x):return norm([(0,F(x))])
 def add(a,b):return norm(list(a)+list(b))
 def neg(a):return tuple((e,-c) for e,c in a)
 def sub(a,b):return add(a,neg(b))
 def mul(a,b):return norm((e+f,c*v) for e,c in a for f,v in b)
 def scale(a,c):return norm((e,v*c) for e,v in a)
 def z(e):return norm([(e,F(1))])
 def cos(e):return scale(add(z(e),z(-e)),F(1,2))
 def sin(e):return scale(mul(sub(z(e),z(-e)),z(-n//4)),F(1,2))
 pairs=list(combinations(range(n),2));N=n//2
 vec=[]
 for k in ks:
  T=[];U=[];V=[]
  for i,j in pairs:
   tv=cos(k*(i-j));uv=cos(k*(i+j));vv=sin(k*(i+j))
   if (i-j)%2==0:
    tv=add(tv,rat(F(1,N-1)))
    uv=add(uv,scale(add(cos(2*k*i),cos(2*k*j)),F(1,N-2)))
    vv=add(vv,scale(add(sin(2*k*i),sin(2*k*j)),F(1,N-2)))
   T.append(tv);U.append(uv);V.append(vv)
  vec += [(k,"T",T),(k,"U",U),(k,"V",V)]
 for k,kind,x in vec:
  for i in range(n):
   for color in [0,1]:
    degree=zero
    for e,value in zip(pairs,x):
     if i in e:
      j=e[1] if e[0]==i else e[0]
      if j%2==color:degree=add(degree,value)
    assert degree==zero
 for k,kind,x in vec:
  for l,kind2,y in vec:
   inner=zero
   for a,b in zip(x,y):inner=add(inner,mul(a,b))
   if kind==kind2=="T":
    expected=(F(n*n,4) if k==l else 0)-F(n*n,2*(n-2))
   elif kind==kind2 and k==l:
    expected=F(n*n*(n-5),4*(n-4))
   else:expected=0
   assert inner==rat(expected),(n,k,kind,l,kind2,inner,expected)
 # Exact four-phase identity for several integer pair coefficient vectors.
 for trial in range(3):
  f=[rng.randrange(-2,3) for _ in pairs]
  for k in ks:
   q=[]
   for phase in range(4):
    wave=[cos(k*i+phase*n//8) for i in range(n)]
    value=zero
    for (i,j),a in zip(pairs,f):value=add(value,scale(mul(wave[i],wave[j]),a))
    q.append(value)
   lhs=zero
   for a in q:lhs=add(lhs,mul(a,a))
   sums=[]
   for typ in ["T","U","V"]:
    value=zero
    for (i,j),a in zip(pairs,f):
     x=cos(k*(i-j)) if typ=="T" else cos(k*(i+j)) if typ=="U" else sin(k*(i+j))
     value=add(value,scale(x,a))
    sums.append(value)
   rhs=add(mul(sums[0],sums[0]),scale(add(mul(sums[1],sums[1]),mul(sums[2],sums[2])),F(1,2)))
   assert lhs==rhs
 M=len(ks)
 toeplitz_min=F(n*n*(n-2-2*M),4*(n-2))
 hankel_min=F(n*n*(n-5),8*(n-4))
 assert min(toeplitz_min,hankel_min)>=F(n*n,16)
 return dict(n=n,frequencies=ks,dimension=3*M,gram="exact cyclotomic identity",four_phase_identity="exact",toeplitz_frame_min=str(toeplitz_min),hankel_frame_min=str(hankel_min),certified_min=str(F(n*n,16)))
frames=[check_frame(16,[1]),check_frame(32,[1,2,3])]
print(json.dumps(dict(scope="Exact algebra checks for the spatial zero-margin quartic correction. The general allowed-margin inverse and residual bound are cited prerequisites; no full PSD or Erdos30 result is claimed.",raw_identity_checks=raw_checks,exact_fourier_frames=frames),indent=2))
