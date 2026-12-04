"""Independent pure-Python verification of all slope-four rectangle witnesses.
Use the attached data table; no finite-field search. The final powers are for the
actual normalized exponent congruent to -1 and -4, not just the auxiliary radial map."""
from pathlib import Path
import json,math,hashlib,sys
P=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name('quartic-rectangle-effective.tsv')
def powr(x,e,f):
 a=1
 while e:
  if e&1:a=f(a,x)
  x=f(x,x);e>>=1
 return a
def rem(a,p):
 while a.bit_length()>=p.bit_length():a^=p<<(a.bit_length()-p.bit_length())
 return a
def pgcd(a,b):
 while b:a,b=b,rem(a,b)
 return a
def base(m,p):
 def f(a,b):
  x=0
  while b:
   k=b&-b;x^=a<<(k.bit_length()-1);b^=k
  return rem(x,p)
 assert powr(2,2**m,f)==2
 for r in range(2,m+1):
  if m%r==0 and all(r%i for i in range(2,math.isqrt(r)+1)):assert pgcd(powr(2,2**(m//r),f)^2,p)==1
 return f
def trace(a,m,f):
 o=0
 for i in range(m):o^=a;a=f(a,a)
 assert o in (0,1);return o
def tower(m,f,c):
 mask=2**m-1
 assert trace(c,m,f)==1
 def mul(X,Y):
  a=X&mask;b=X>>m;h=Y&mask;j=Y>>m;bj=f(b,j)
  return (f(a,h)^(bj if c==1 else f(c,bj)))^((f(a,j)^f(b,h)^bj)<<m)
 return mul
def solver(m,f):
 B={}
 for i in range(m):
  z=1<<i;x=f(z,z)^z
  while x:
   k=x.bit_length()-1
   if k not in B:B[k]=(x,z);break
   a,b=B[k];x^=a;z^=b
 assert len(B)==m-1
 def solve(y):
  x=y;z=0
  while x:
   a,b=B[x.bit_length()-1];x^=a;z^=b
  assert f(z,z)^z==y;return z
 return solve
def normalize(p):
 while p and not p[-1]:p.pop()
 return p
def squared_free(B,R,f,iv):
 # Independent resultant computation by the determinant of multiplication by
 # the cubic in the companion algebra K(v)[t]/(t^4+t+C), at 42 distinct v.
 # Interpolation is unnecessary: compare 42 scalar values against the degree-41 formula.
 terms=[(16,0,4),(15,1,3),(21,0,3),(20,0,3),(19,0,3),(22,1,2),(20,1,2),(27,0,2),(25,0,2),(11,4,1),(9,4,1),(19,3,1),(17,3,1),(24,2,1),(22,2,1),(29,1,1),(27,1,1),(34,0,1),(32,0,1),(31,0,1),(29,0,1),(0,7,0),(5,6,0),(16,5,0),(21,4,0),(20,3,0),(25,2,0),(36,1,0),(41,0,0)]
 coeff=[0]*42
 for j,b,r in terms:coeff[j]^=f(powr(B,b,f),powr(R,r,f))
 def pval(p,a):
  z=0
  for c in p[::-1]:z=f(z,a)^c
  return z
 def determinant(M):
  ans=1
  for i in range(4):
   k=next((j for j in range(i,4) if M[j][i]),None)
   if k is None:return 0
   M[i],M[k]=M[k],M[i];h=M[i][i];ans=f(ans,h);j=iv(h)
   for l in range(i+1,4):
    c=f(M[l][i],j);M[l]=[u^f(c,v) for u,v in zip(M[l],M[i])]
  return ans
 for v in range(1,43):
  C=v^f(B,iv(powr(v,4,f)));v2=f(v,v);v3=f(v2,v)
  g=[C^f(R,iv(v3)),f(C^1,v2^1),v2^1,C^1^v2];cols=[]
  for _ in range(4):
   cols.append(g);g=[f(C,g[3]),g[0]^g[3],g[1],g[2]]
  # Res(unscaled quartic, unscaled cubic) has denominator v^28 because
  # G=v^3*cubic, F=v^4*quartic, and the original in t is degree seven:
  # H=Res(F,G)/v^12 = v^28 det(mult(cubic)) (4*7+3*4-12=28).
  assert pval(coeff,v)==f(powr(v,28,f),determinant([list(a) for a in zip(*cols)]))
 d=normalize([coeff[i] if i%2 else 0 for i in range(1,len(coeff))]);a=coeff[:];b=d[:];degrees=[]
 while b:
  degrees.append(len(b)-1);inv=iv(b[-1]);q=a[:]
  while len(q)>=len(b):
   h=len(q)-len(b);z=f(q[-1],inv)
   for i,c in enumerate(b):q[h+i]^=f(z,c)
   normalize(q)
  a,b=b,q
 assert len(a)==1 and a[0];return degrees
results=[]
for line in P.read_text().splitlines():
 low,e,tail,eta,trial,Braw,Rraw,rc,nc,*pts=line.split();low,e,tail,eta= int(low),int(e),int(tail),int(eta,16);m=low*e;q=2**m
 f0=base(low,(1<<low)^tail);f=f0 if e==1 else tower(low,f0,eta)
 K=lambda a:powr(a,q-2,f)
 cv=lambda s:(lambda y:int(y[0],16)^(int(y[1],16)<<low))(s.split(':'))
 B,R=cv(Braw),cv(Rraw);assert B and R and len(pts)==int(nc)>=3
 cells=[tuple(map(cv,p.split(','))) for p in pts];assert len(set(t^z for t,z in cells))==len(cells)
 etaL=K(cells[0][1]);L=tower(m,f,etaL);AS=solver(m,f)
 fix=[];out=None
 # Rational AS covers for the component certificates use c=1 (base F2) or W (F4).
 if low==83:
  c=1 if e==1 else 1<<low
  assert trace(c,m,f)==1 and (e==1 or f(c,c)^c==1)
 for t,z in cells:
  assert trace(K(t),m,f)==0 and trace(K(z),m,f)==1
  v=t^z;pol=f(t,t)^t^1
  assert B==f(powr(t,4,f)^z,powr(v,4,f)) and R==f(f(t,f(z,z)),f(f(pol,pol),powr(v,3,f)))
  if low==83:
   assert f(AS(K(t)),AS(K(t)))^AS(K(t))==K(t)
   w=AS(K(z)^c);assert f(w,w)^w==K(z)^c
  a=K(t);S=K(1^f(a,z));Tx=1^S;lam=AS(f(a,a));A=f(lam,S)
  s=AS(f(A,K(f(Tx,Tx)))^etaL);x=f(Tx,s)^(Tx<<m)
  d=(q-1)*((3*pow(2,-1,q+1))%(q+1))-1;dinv=pow(d,-1,q*q-1);ge=(dinv*4*q)%(q*q-1)
  y=powr(x,ge,L)^powr(x^1,ge,L);yt=y>>m;ya=y%(1<<m)
  assert f(yt,yt)==R and f(ya,ya)^f(ya,yt)^f(etaL,f(yt,yt))==B
  if out is None:out=y
  if y!=out:
   assert y^yt==out;x^=x>>m
  fix.extend([x,x^1])
 assert len(set(fix))==len(fix)
 xinv=[powr(x,dinv,L) for x in fix];delta=xinv[0]^xinv[1]
 assert delta and all(xinv[i]^xinv[i+1]==delta for i in range(0,len(fix),2))
 invdelta=powr(delta,q*q-2,L);xs=[L(x,invdelta) for x in xinv];total=powr(invdelta,d,L)
 assert len(set(xs))==len(xs) and all(powr(x,d,L)^powr(x^1,d,L)==total for x in xs)
 primesq=squared_free(B,R,f,K) if low==83 else None
 results.append(dict(m=m,exponent=hex(d),base_degree=low,base_tail=tail,extension_layers=[e,hex(etaL)],normalized_slope4_6plus_inputs=[hex(x) for x in xs],normalized_increment_one_output=hex(total),resultant_gcd_remainder_degrees=primesq))
mset=set(r['m'] for r in results)
cover={m:next(t for t in sorted(mset) if m%t==0 and (m//t)%2==1) for m in range(6,128) if m%4}
# m=8: reuse the exact dimension-16 table archived at b382d718... .
m=8;q=2**m;f=base(16,65581);d=(q-1)*((3*pow(2,-1,q+1))%(q+1))-1
assert d==33149 and all(powr(x,d,f)^powr(x^1,d,f)==10533 for a in [782,834,1492] for x in [a,a^1])
print(json.dumps(dict(table_sha256=hashlib.sha256(P.read_bytes()).hexdigest(),rows=results,all_hard_degrees_below_128_via_odd_index=cover,small_even_control=dict(m=8,exponent=d,output=10533,base_model=65581,pairs=[782,834,1492])),indent=2))
