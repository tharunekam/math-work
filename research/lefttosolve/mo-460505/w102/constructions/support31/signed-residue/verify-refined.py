"""Exact independent column verifier: no optimizer, all Python integer arithmetic."""
from pathlib import Path
from itertools import product
from math import comb,prod
import json,hashlib
P=Path(__file__).resolve().parent
H=json.loads((P/'unresolved-ranks.json').read_text())
assert hashlib.sha256((P/'unresolved-ranks.json').read_bytes()).hexdigest()=='28781c4eb02ebe200d038b3b6b42890fc51df69db5b10d071f5d1c37f85e98f4'
assert len(H)==len({(tuple(h),r) for h,r in H})==62

def C(n,k):return comb(n,k) if 0<=k<=n else 0
def tuples(s,total=None):
 for t in product(*(range(x+1) for x in s)):
  if total is None or sum(t)==total:yield t
def pairs(n):return [(i,j) for i in range(n) for j in range(i,n)]
def pc(x):return [C(x[i],2) if i==j else x[i]*x[j] for i,j in pairs(len(x))]
def pick(s,a):return prod(C(x,y) for x,y in zip(s,a))
def dot(x,y):
 assert len(x)==len(y)
 return sum(a*b for a,b in zip(x,y))
def K(n,k,u):return sum((-1)**j*2**(k-j)*C(u,j)*C(n-u,k-j) for j in range(k+1))
def info(h):
 assert len(h)==12 and sum(h)==31 and sum((i+1)*a for i,a in enumerate(h))==108
 w=[i+1 for i,v in enumerate(h) if v];s=[h[i-1] for i in w]
 pos=[i for i,a in enumerate(w) if a%3==1];neg=[i for i,a in enumerate(w) if a%3==2];a=sum(s[i] for i in pos);b=sum(s[i] for i in neg);t=a+b;wr=sum(w[i]*s[i] for i in pos+neg)
 lo=max([1]+[i+1 for i,B in enumerate([0,12,24,34,38,51,75]) if wr>B]+([5] if t>10 else []))
 hi=min(7,t//2-int(t%2==0 and (b-t//2)%2!=0))
 return w,s,pos,neg,a,b,lo,hi
D={(tuple(h),r) for h,r in H}
for h,r in D:
 w,s,pos,neg,a,b,lo,hi=info(h)
 assert lo<=r<=hi
seen=set();ncols=0
for cert in json.loads((P/'refined-cert.json').read_text()):
 h=tuple(cert['hist']);r=cert['rank'];assert (h,r) in D-seen;seen.add((h,r))
 w,s,pos,neg,a,b,lo,hi=info(h);n=len(w);S=[81]+s;W=[0]+w
 terms=[t for t in tuples([3]*n) if sum(t)<=3]
 fourth=sorted(tuples([4]*n,4),key=lambda t:tuple(i for i,c in enumerate(t) for _ in range(c)))
 fourth=[t for t in fourth if pick(s,t)>0];L=[]
 for t in fourth:
  row=[]
  for i,j in pairs(n):
   beta=tuple(x-(k==i)-(k==j) for k,x in enumerate(t));rem=tuple(x-(k==i)-(k==j) for k,x in enumerate(s))
   row.append(0 if min(beta)<0 else min(x//y for x,y in zip(rem,beta) if y>0))
  L.append(row)
 mac=[(i,j) for i in range(a+1) for j in range(b+1) if i+j>=4]
 rhs_eq=[pick(s,t)*(3**(7-sum(t))-1)//2 for t in terms]+[x*(1+3*y) for x,y in zip(S,W)]+[(3**(7-r)-1)//2]
 rhs_ub=pc(S)
 for t,l in zip(fourth,L):rhs_ub.extend([-13*pick(s,t),39*pick(s,t)+27*dot(l,pc(s))])
 rhs_ub.append(39*C(31,4)+27*14*C(31,2))
 mr=[K(a,i,0)*K(b,j,0) for i,j in mac]
 (rhs_eq if 2*r==a+b else rhs_ub).extend(mr)
 # Refine sign classes to exact integer weight classes.  The quotient
 # D-isotropic dimension is t-2r with determinant (-1)^(b+r).
 res=sorted(pos+neg); q=a+b-2*r; delta=1 if (b+r)%2==0 else 2
 ref_eq=[]; ref_ub=[]
 for t in tuples([s[i] for i in res]):
  if sum(t)<4:continue
  norm=sum(k*(1 if i in pos else -1) for i,k in zip(res,t))%3
  force=q==0 or (q==1 and norm!=delta) or (q==2 and delta==1 and norm==0)
  (ref_eq if force else ref_ub).append(t)
 def ref_rhs(t):return prod(K(s[i],k,0) for i,k in zip(res,t))
 rhs_eq.extend(map(ref_rhs,ref_eq));rhs_ub.extend(map(ref_rhs,ref_ub))
 eq=len(rhs_eq);rhs=rhs_eq+rhs_ub
 assert eq==cert['equalities'] and len(rhs)-eq==cert['inequalities']
 v=[0]*len(rhs);ids=set()
 for i,x in cert['coeff']:
  assert 0<=i<len(v) and i not in ids and isinstance(x,int) and x!=0;ids.add(i);v[i]=x
 assert min(v[eq:])>=0 and dot(v,rhs)==cert['sum']<0
 nx=ny=0
 for x in tuples(s):
  weight=dot(w,x);u=sum(s[i]-x[i] for i in pos);z=sum(s[i]-x[i] for i in neg)
  if not 24<=weight<=75 or weight%3 or u+z in (1,2,3):continue
  ce=[pick(x,t) for t in terms]+[0]*(n+1)+[int(u+z==0)];cu=[0]*len(pc(S))
  for t in fourth:cu.extend([-pick(x,t),3*pick(x,t)])
  cu.append(3*C(sum(x),4))
  mc=[2*(3**r*int((u,z)==(i,j))-K(a,i,u)*K(b,j,z)) for i,j in mac]
  (ce if 2*r==a+b else cu).extend(mc)
  def ref_val(t):
   om=tuple(s[i]-x[i] for i in res)
   return 2*(3**r*int(om==t)-prod(K(s[i],k,u) for i,k,u in zip(res,t,om)))
  ce.extend(map(ref_val,ref_eq));cu.extend(map(ref_val,ref_ub))
  assert dot(v,ce+cu)>=0;nx+=1
 for c in tuples([min(4,a) for a in S],4):
  ce=[0]*len(terms)+list(c)+[0];cu=pc(c)
  for t,l in zip(fourth,L):
   host=int(c==(0,)+t);cu.extend([27*host,27*(dot(l,pc(c[1:]))-3*host)])
  cu.append(27*(14*C(4-c[0],2)-3*int(c[0]==0)))
  (ce if 2*r==a+b else cu).extend([0]*len(mac))
  ce.extend([0]*len(ref_eq));cu.extend([0]*len(ref_ub))
  assert dot(v,ce+cu)>=0;ny+=1
 assert [nx,ny]==cert['columns'];ncols+=nx+ny
 print('exact',list(h),'rank',r,'columns',nx,ny,'rhs',cert['sum'])
left=D-seen;left_hist={h for h,r in left}
assert len(D)==62 and len(seen)==3 and len(left)==59 and len(left_hist)==42
print('exact coverage:',len(D),'input rank pairs,',len(seen),'excluded,',ncols,'columns;',len(left),'unresolved rank pairs in',len(left_hist),'histograms')
(P/'refined-unresolved.json').write_text(json.dumps([[list(h),r] for h,r in sorted(left)],separators=(',',':'))+'\n')
