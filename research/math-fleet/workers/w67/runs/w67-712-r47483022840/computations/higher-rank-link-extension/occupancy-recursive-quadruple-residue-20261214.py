from itertools import combinations,product
from collections import Counter
from math import comb,factorial
from functools import reduce
from operator import xor
from fractions import Fraction as F
S=10**65; T=10**50

def parts(n,m=None):
 if not n: yield ();return
 for i in range(1,min(n,m or n)+1):
  for p in parts(n-i,i):yield (i,)+p

def key(x):return tuple(sorted(filter(None,x),reverse=True))

def prepare(r,q,extra):
 missing={(r-1,1)}|({extra} if extra else set());out=[]
 for x0 in parts(r):
  x=list(x0);k=key(x)
  if len(x)==1 or k in missing:continue
  occ=[];abs=[]
  for i in range(len(x)+1):
   y=x.copy()
   if i==len(x):y.append(1)
   else:y[i]+=1
   cs=[key([v-(l==j) for l,v in enumerate(y)]) for j in range(len(y))]
   if any(z in missing for z in cs):continue
   cs.remove(k)
   if i==len(x):abs=[cs]*(q-len(x))
   else:occ.append(cs)
  mass=factorial(q)//factorial(q-len(x))
  for v in Counter(x).values():mass//=factorial(v)
  mass*=factorial(r)
  for v in x:mass//=factorial(v)
  out.append((k,occ,abs,mass))
 return out

def integ(rate,es):
 pol={0:1}
 for e in es:
  p=pol.copy()
  for v,c in pol.items():p[v+e]=p.get(v+e,0)-c
  pol=p
 lo=hi=0
 for v,c in pol.items():
  if c:
   n=c*rate*S;d=rate+v
   lo+=n//d;hi+=-(-n//d)
 assert lo<=S and hi>=0
 return max(0,lo),min(S,hi)

def score(r,q,prep,rates,t,kind,details=False):
 m=comb(q,t-1)//t
 if kind=='design': ns={t:comb(q,t)-m};bs={0:comb(q,t+1)-m*(q-t),1:m*(q-t)}
 elif kind=='empty':ns={0:comb(q,t)};bs={0:comb(q,t+1)}
 elif kind=='full':ns={};bs={t+1:comb(q,t+1)}
 lo=hi=0; fs=gs=None
 for k,occ,abs,mass in prep:
  oes=[sum(rates[c] for c in cs) for cs in occ];aes=[sum(rates[c] for c in cs) for cs in abs]
  if len(k)==r:hist={j:n*factorial(r) for j,n in ns.items()}
  elif len(k)==r-1:hist={j:n*(r-1)*factorial(r)//2 for j,n in bs.items()}
  else:hist={0:mass}
  for j,n in hist.items():
   l,h=integ(rates[k],oes+aes[j:]);lo+=n*l;hi+=n*h
  if details and len(k)>=r-1:
   vals=[integ(rates[k],oes+aes[j:]) for j in range(len(aes)+1)]
   if len(k)==r:fs=vals
   else:gs=vals
 den=q**r-q
 if details:return lo*T//(S*den),-(-hi*T//(S*den)),fs,gs
 return lo*T//(S*den),-(-hi*T//(S*den))

def rates0(r,prep,p,d,a,b):return {k:p**len(k)*d**(r-len(k))*a**k.count(1)*b**(r-k.count(1)) for k,*_ in prep}

def design_check(q):
 H=[h for h in combinations(range(q),4) if reduce(xor,h)==0]
 c=Counter(f for h in H for f in combinations(h,3)); assert len(c)==comb(q,3) and set(c.values())=={1}
 b=Counter(sum(reduce(xor,f)==0 for f in combinations(h,4)) for h in combinations(range(q),5));assert b==Counter({0:comb(q,5)-len(H)*(q-4),1:len(H)*(q-4)})
 return len(H),dict(b)

def criterion(r,q,fs,gs):
 # directed interval operations on scaled values, exact Fraction endpoints
 def iv(z):return tuple(F(x,S) for x in z)
 def add(a,b):return a[0]+b[0],a[1]+b[1]
 def mul(a,c):return (a[0]*c,a[1]*c) if c>=0 else (a[1]*c,a[0]*c)
 def sub(a,b):return add(a,mul(b,-1))
 f=list(map(iv,fs));g=list(map(iv,gs));t=4;R=F(r-1,2);u=q-t+1
 A=mul(sub(f[t],f[0]),F(1,t));B=sub(g[1],g[0]);K2=mul(sub(sub(g[t+1],g[0]),mul(B,t+1)),F(1,comb(t+1,2)))
 L=add(mul(f[0],-1),mul(add(mul(A,t),mul(B,R)),q-t));P=sub(mul(A,u),mul(K2,R*u/2));Z=sub(L,mul(P,t))
 return tuple((float(a[0]),float(a[1])) for a in [L,P,Z]),L[0]>0 and P[0]>0 and Z[1]<0

if __name__=='__main__':
 for q in [8,16]:
  r=q-4;t=4;print('design',q,design_check(q),flush=True)
  ex=[None] if r==4 else [None,(2,)*(r//2)]
  best=None
  for extra,p,d,a,b in product(ex,[1,2],[2,3,4],[1,5],[1,4]):
   if p>=d or (a,b) not in [(1,1),(5,4)]:continue
   prep=prepare(r,q,extra);rt=rates0(r,prep,p,d,a,b)
   s=score(r,q,prep,rt,t,'design')
   if best is None or s[0]>best[0][0]:best=(s,extra,p,d,a,b)
  print('best grid',best,flush=True)
  _,extra,p,d,a,b=best;prep=prepare(r,q,extra);rt=rates0(r,prep,p,d,a,b);rt={k:v*10000 for k,v in rt.items()}
  s=score(r,q,prep,rt,t,'design');base=s
  trials=accept=0
  for sweep in range(2):
   for k in rt:
    v=rt[k];w=v
    for num,den in [(2,3),(3,2)]:
     rt[k]=v*num//den;ss=score(r,q,prep,rt,t,'design');trials+=1
     if ss[0]>s[1]:s=ss;w=rt[k];accept+=1
    rt[k]=w
  res=score(r,q,prep,rt,t,'design',True);print('result',q,base,res[:2], 'empty',score(r,q,prep,rt,t,'empty'),'full',score(r,q,prep,rt,t,'full'),'criterion',criterion(r,q,*res[2:]),'trials',trials,'accept',accept,flush=True)
  print('rates',rt,flush=True)
