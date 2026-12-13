import json,math,collections,sys,itertools

def gp(p):
 for a in range(1,math.isqrt(p)+1):
  b=math.isqrt(p-a*a)
  if b*b+a*a==p:return b,a
 raise ValueError(p)
def norm(z):return z[0]*z[0]+z[1]*z[1]
def val(z,g):
 p=norm(g);x,y=z;a,b=g;e=0
 while (a*x+b*y)%p==0 and (a*y-b*x)%p==0:
  x,y=(a*x+b*y)//p,(a*y-b*x)//p;e+=1
 return e

def run(rows):
 out=[]
 for row in rows:
  k=row['k'];ps,qs=row['ps'],row['qs'];P=math.prod(p**k for p in ps);Q=math.prod(q**k for q in qs);r=row['r'];A=[(x//Q,y//Q) for x,y in row['A']];B=[(x//P,y//P) for x,y in row['B']];res=[]
  for U,V,P_,Q_,primes in [(A,B,P,Q,qs),(B,A,Q,P,ps)]:
   words=[]
   for b in V:
    w=[]
    for q in primes:
     g=gp(q);a=min(k,val(b,g));assert val(b,(g[0],-g[1]))>=k-a;w.append(a)
    words.append(w)
   pairs=trips=cliques=strong=primitive=prim_strong=0;max_fiber=max_prim=0
   for a in U:
    g=math.gcd(*a);P0=P_//math.gcd(P_,g*g);assert norm((a[0]//g,a[1]//g))%P0==0
    strict=P0**3>(4*r*r)**3*Q_**2;strong+=strict;primitive+=P0==P_;prim_strong+=(strict and P0==P_)
    s=norm(a)//P_;f=collections.defaultdict(list)
    for j,b in enumerate(V):f[Q_*s+P_*(norm(b)//Q_)-2*(a[0]*b[0]+a[1]*b[1])].append(j)
    mmax=max(map(len,f.values()));max_fiber=max(max_fiber,mmax)
    if P0==P_:max_prim=max(max_prim,mmax)
    if strict:assert mmax<=2
    for F in f.values():
     m=len(F)
     if m<=1:continue
     for i,j in itertools.combinations(F,2):
      b,c=V[i],V[j];D=math.prod(q**abs(x-y) for q,x,y in zip(primes,words[i],words[j]));s2=norm((b[0]-c[0],b[1]-c[1]));assert s2%(P0*(Q_//D))==0;assert P0<=4*r*r*D;pairs+=1
     for i,j,l in itertools.combinations(F,3):
      dprod=math.prod(q**(abs(x-y)+abs(x-z)+abs(y-z)) for q,x,y,z in zip(primes,words[i],words[j],words[l]));assert dprod<=Q_**2;assert P0**3<=(4*r*r)**3*Q_**2;trips+=1
     assert P0**(m*(m-1)//2)<=(4*r*r)**(m*(m-1)//2)*Q_**(m*m//4);cliques+=1
   res.append(dict(strong_pins=strong,primitive_pins=primitive,primitive_strong=prim_strong,pairs=pairs,triples=trips,cliques=cliques,max_fiber=max_fiber,max_primitive_fiber=max_prim))
  out.append(dict(n=len(A),sides=res))
 return out
if __name__=='__main__':print(json.dumps(run(json.load(open(sys.argv[1]))),indent=2))
