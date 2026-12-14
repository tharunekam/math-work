from itertools import combinations
from collections import Counter
from fractions import Fraction as F
from math import comb,factorial
q=11;r=8
H=[(0,1,3),(0,1,7),(0,1,8),(0,2,5),(0,4,10),(0,6,9),(1,2,4),(1,5,9),(1,6,10),(2,3,7),(2,6,8),(2,9,10),(3,4,6),(3,5,10),(3,8,9),(4,5,8),(4,7,9),(5,6,7),(7,8,10)]
rates={'1,1,1,1,1,1,1,1':390625,'2,1,1,1,1,1,1':3000000,'2,2,1,1,1,1':5760000,'2,2,2,1,1':11059200,'3,1,1,1,1,1':7200000,'3,2,1,1,1':13824000,'3,2,2,1':39813120,'3,3,1,1':33177600,'3,3,2':254803968,'4,1,1,1,1':17280000,'4,2,1,1':33177600,'4,2,2':254803968,'4,3,1':119439360,'4,4':764411904,'5,1,1,1':41472000,'5,2,1':119439360,'5,3':764411904,'6,1,1':99532800,'6,2':764411904}
missing={'7,1','2,2,2,2'}
def key(x):return ','.join(map(str,sorted(filter(None,x),reverse=True)))
def parts(n,m=None):
 if not n: yield [];return
 for i in range(1,min(n,m or n)+1):
  for p in parts(n-i,i):yield [i]+p
def factors(x):
 k=key(x);occ=[];abs=[]
 for i in range(len(x)+1):
  y=x.copy()
  if i==len(x):y.append(1)
  else:y[i]+=1
  cs=[key([v-(l==j) for l,v in enumerate(y)]) for j in range(len(y))]
  if any(z in missing for z in cs):continue
  cs.remove(k)
  if i==len(x):abs=[cs]*(q-len(x))
  else:occ.append(cs)
 return k,occ,abs
def inte(y,j):
 k,occ,abs=y; rate=rates[k];poly={0:1}
 for cs in occ+abs[j:]:
  e=sum(rates[k] for k in cs);p=poly.copy()
  for v,c in poly.items():p[v+e]=p.get(v+e,0)-c
  poly=p
 return sum((F(c*rate,rate+v) for v,c in poly.items()),F())
def coefs():
 f=[inte(factors([1]*r),j) for j in range(4)];g=[inte(factors([2]+[1]*(r-2)),j) for j in range(5)];R=F(r-1,2)
 A1=f[3]-f[2]; A2=f[3]-2*f[2]+f[1];A3=f[3]-3*f[2]+3*f[1]-f[0]; B=g[1]-g[0];a2=g[2]-2*g[1]+g[0];a3=g[3]-3*g[2]+3*g[1]-g[0];a4=g[4]-4*g[3]+6*g[2]-4*g[1]+g[0]
 M=-f[3]+R*(q-3)*B;X=M/3+(q-2)*A1;Y=-M/3-R*a2
 assert min(A1,A2,A3,a2,a3,a4)>=0
 return f,g,R,A1,A2,A3,a2,a3,a4,X,Y
def score():
 f,g,R,A1,A2,A3,a2,a3,a4,X,Y=coefs()
 d=Counter(e for h in H for e in combinations(h,2));assert len(H)==len(set(H))==19 and len(d)==comb(q,2) and Counter(d.values())=={1:54,3:1}
 bs=Counter(sum(set(h)<=set(s) for h in H) for s in combinations(range(q),4));assert [bs[j] for j in range(5)]==[181,146,3,0,0]
 z=factorial(r)*((comb(q,3)-len(H))*f[3]+R*sum(bs[j]*g[j] for j in range(5)))
 for x in parts(r):
  if len(x)==1 or len(x)>=r-1 or key(x) in missing:continue
  mass=factorial(q)//factorial(q-len(x))
  for v in Counter(x).values():mass//=factorial(v)
  mass*=factorial(r)
  for v in x:mass//=factorial(v)
  z+=mass*inte(factors(x),0)
 return z/(q**r-q)
def verify():
 f,g,R,A1,A2,A3,a2,a3,a4,X,Y=coefs()
 cand=2*Y-R*a2;K2=a2+F(2,3)*a3+F(1,6)*a4
 gap=None;cases=0
 for m in range(comb(q,3)+1):
  for U in range(comb(q,2)+1):
   D=3*m-comb(q,2)+U;J=U+D
   if D<0 or J<=2:continue
   W=min(comb(U,2),(q-2)*U);P=min(comb(D,2),(q-4)*D//2);L=min(D*(q-2)//3,comb(D,3))
   loss=max(X*U+Y*D-A2*W-R*(a2*P+a3*L+a4*(L//4)),X*U+Y*D-A2*W-R*(K2*P+(K2-a2)*D))
   diff=loss-cand;cases+=1;gap=diff if gap is None else min(gap,diff)
   assert diff>0,(m,U,D)
 assert cases==8762
 return cases,gap
def floor(s):return s.numerator*10**50//s.denominator
if __name__=='__main__':
 best=score();assert floor(best)==60749920325521540130599410694216215125212228710275
 print('initial',floor(best),verify()[0])
 for k in rates:rates[k]*=10000
 tested=accepted=0
 for sweep in range(3):
  for k in rates:
   v=rates[k];w=v
   for num,den in [(4,5),(5,4),(2,3),(3,2)]:
    rates[k]=v*num//den
    s=score();tested+=1
    if s>best:best=s;w=rates[k];accepted+=1
   rates[k]=w
 assert score()==best and tested==228 and accepted==36
 assert floor(best)==60805819814457435653860657867678637309753506422328
 assert floor(best)>60781123691629910332664045496183391397599273751114
 print('final',floor(best),verify()[0],tested,accepted)
 print('rates',rates)
