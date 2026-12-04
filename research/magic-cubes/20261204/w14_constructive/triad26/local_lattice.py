"""Find complete prime-constrained affine lattices in the explicit ordinary groups."""
from bases import *
from collections import deque
def vp(x,p):
 if not x:return 10**9
 def v(t):
  n=0
  while t%p==0:n+=1;t//=p
  return n
 return v(abs(x.numerator))-v(x.denominator)
def quot(r):
 p=3 if r==9 else 41;n=3 if r==9 else 1;d=ds[r]
 cob=lambda s:Matrix([[int(t) for t in z.split(',')] for z in s.strip('[]').split(';')])
 U,M=map(cob,(h/f'gram{r}.log').read_text().splitlines()[:2]);org=[tuple(map(F,g)) for g in json.loads((h/f'base{r}.json').read_text())['ordinary']];B=[lin(org,U[:,i]) for i in range(r)]
 def red41(P):
  if P is None or P[0].denominator%p==0:return None
  return tuple(a.numerator*pow(a.denominator,-1,p)%p for a in P)
 def eq(P,Q):
  if p==41:return red41(P)==red41(Q)
  nQ=None if Q is None else (Q[0],-Q[1]);R=add(P,nQ)
  return R is None or vp(R[0],3)<=-4
 def allowed(P):
  if P is None:return False
  x,y=P;return vp(2*y/(36*d-y),p)>=n
 V=[tuple([0]*r)];P=[None];rels=[];trans=[];i=0
 while i<len(V):
  vi=V[i];pp=P[i];edges=[]
  for k,q in enumerate(B):
   w=[*vi];w[k]+=1;Q=add(pp,q)
   j=next((j for j,p0 in enumerate(P) if eq(Q,p0)),None)
   if j is None:
    j=len(P);P.append(Q);V.append(tuple(w));assert j<120
   rels.append([a-b for a,b in zip(w,V[j])]);edges.append(j)
  trans.append(edges);i+=1
 H=hermite_normal_form(Matrix(rels).T).T;assert abs(H.det())==len(V)
 good=[i for i,Q in enumerate(P) if allowed(Q)]
 assert len(good)==1,'unexpected coset count'
 w=V[good[0]]
 print('rank',r,'finite image order',len(V),'target coset',good[0],'representative',w,'kernel determinant',H.det(),flush=True)
 (h/f'local{r}.json').write_text(json.dumps(dict(p=p,order=len(V),target=good,representatives=V,edges=trans,kernel=[[int(a) for a in row] for row in H.tolist()],coset=w),indent=1)+'\n')
if __name__=='__main__':
 for r in (9,10):quot(r)
