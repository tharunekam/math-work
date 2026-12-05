"""Exact independent column verifier: no optimizer, all Python integer arithmetic."""
from pathlib import Path
from itertools import product
from math import comb,prod
from functools import lru_cache
import json,hashlib
P=Path(__file__).resolve().parent
H=json.loads((P/'refined-unresolved.json').read_text())
assert hashlib.sha256((P/'refined-unresolved.json').read_bytes()).hexdigest()=='8ff229d45d4acaa187b4c351aa565da402ddc24e2d40840d7e53a030665a532d'
assert len(H)==len({(tuple(h),r) for h,r in H})==59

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
@lru_cache(None)
def K(n,k,u):return sum((-1)**j*2**(k-j)*C(u,j)*C(n-u,k-j) for j in range(k+1))
def info(h):
 assert len(h)==12 and sum(h)==31 and sum((i+1)*a for i,a in enumerate(h))==108
 w=[i+1 for i,v in enumerate(h) if v];s=[h[i-1] for i in w]
 pos=[i for i,a in enumerate(w) if a%3==1];neg=[i for i,a in enumerate(w) if a%3==2];a=sum(s[i] for i in pos);b=sum(s[i] for i in neg);t=a+b;wr=sum(w[i]*s[i] for i in pos+neg)
 lo=max([1]+[i+1 for i,B in enumerate([0,12,24,34,38,51,75]) if wr>B]+([5] if t>10 else []))
 hi=min(7,t//2-int(t%2==0 and (b-t//2)%2!=0))
 return w,s,pos,neg,a,b,lo,hi
D=set();rankpairs={(tuple(h),r) for h,r in H}
for h,r in rankpairs:
 w,s,pos,neg,a,b,lo,hi=info(h)
 assert lo<=r<=hi
 if r!=6:continue
 res=sorted(pos+neg);N=[i for i in range(len(w)) if i not in res];wr=sum(w[i]*s[i] for i in res)
 for z in tuples([s[i] for i in N]):
  if wr+sum(w[i]*k for i,k in zip(N,z))<=75:D.add((h,r,z))
seen=set();ncols=0
for cert in json.loads((P/'fiber-closed-cert.json').read_text()):
 h=tuple(cert['hist']);r=cert['rank'];z=tuple(cert['z']);assert (h,r,z) in D-seen;seen.add((h,r,z))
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
 # Build exact restricted hyperplane columns for the unique residue span H.
 neutral=[i for i in range(n) if i not in res]
 outside=tuple(s[i]-v for i,v in zip(neutral,z))
 Hrow=tuple(s[i] if i in res else z[neutral.index(i)] for i in range(n))
 def allowed(x):
  if not 24<=dot(w,x)<=75 or dot(w,x)%3:return False
  omit=sum(s[i]-x[i] for i in res)
  if omit in (1,2,3):return False
  return x==Hrow or (omit>0 and sum(w[i]*x[i] for i in res)<=51)
 rows=[x for x in tuples(s) if allowed(x)];assert Hrow in rows
 groups=list(dict.fromkeys(tuple(x[i] for i in res) for x in rows if x!=Hrow))
 # Each row is described by a residue type, a neutral index (or -1 for
 # total neutral weight), a sign and a subtraction constant.
 fe=[];fu=[]
 for g in groups:
  wr=sum(w[i]*k for i,k in zip(res,g))
  for k,i in enumerate(neutral):
   vmax=min(z[k],(51-wr)//w[i])
   if vmax==0:fe.append((g,i,1,outside[k]))
   else:
    fu.append((g,i,-1,outside[k]));fu.append((g,i,1,outside[k]+3*vmax))
  wo=sum(w[i]*k for i,k in zip(neutral,outside));vmax=min(sum(w[i]*k for i,k in zip(neutral,z)),51-wr)
  fu.append((g,-1,1,wo+3*vmax))
 rhs_eq.extend([0]*len(fe));rhs_ub.extend([0]*len(fu))
 eq=len(rhs_eq);rhs=rhs_eq+rhs_ub
 assert eq==cert['equalities'] and len(rhs)-eq==cert['inequalities']
 v=[0]*len(rhs);ids=set()
 for i,x in cert['coeff']:
  assert 0<=i<len(v) and i not in ids and isinstance(x,int) and x!=0;ids.add(i);v[i]=x
 assert min(v[eq:])>=0 and dot(v,rhs)==cert['sum']<0
 nx=ny=0
 for x in rows:
  weight=dot(w,x);u=sum(s[i]-x[i] for i in pos);zneg=sum(s[i]-x[i] for i in neg)
  ce=[pick(x,t) for t in terms]+[0]*(n+1)+[int(u+zneg==0)];cu=[0]*len(pc(S))
  for t in fourth:cu.extend([-pick(x,t),3*pick(x,t)])
  cu.append(3*C(sum(x),4))
  mc=[2*(3**r*int((u,zneg)==(i,j))-K(a,i,u)*K(b,j,zneg)) for i,j in mac]
  (ce if 2*r==a+b else cu).extend(mc)
  def ref_val(t):
   om=tuple(s[i]-x[i] for i in res)
   return 2*(3**r*int(om==t)-prod(K(s[i],k,u) for i,k,u in zip(res,t,om)))
  ce.extend(map(ref_val,ref_eq));cu.extend(map(ref_val,ref_ub))
  def fval(desc):
   g,i,sgn,con=desc
   if x==Hrow or tuple(x[k] for k in res)!=g:return 0
   xval=x[i] if i>=0 else sum(w[k]*x[k] for k in neutral)
   return sgn*(3*xval-con)
  ce.extend(map(fval,fe));cu.extend(map(fval,fu))
  assert dot(v,ce+cu)>=0;nx+=1
 for c in tuples([min(4,a) for a in S],4):
  ce=[0]*len(terms)+list(c)+[0];cu=pc(c)
  for t,l in zip(fourth,L):
   host=int(c==(0,)+t);cu.extend([27*host,27*(dot(l,pc(c[1:]))-3*host)])
  cu.append(27*(14*C(4-c[0],2)-3*int(c[0]==0)))
  (ce if 2*r==a+b else cu).extend([0]*len(mac))
  ce.extend([0]*len(ref_eq));cu.extend([0]*len(ref_ub))
  ce.extend([0]*len(fe));cu.extend([0]*len(fu))
  assert dot(v,ce+cu)>=0;ny+=1
 assert [nx,ny]==cert['columns'];ncols+=nx+ny
 print('exact',list(h),'rank',r,'columns',nx,ny,'rhs',cert['sum'])
left=D-seen
closed={(h,r) for h,r,z in D}-{(h,r) for h,r,z in left}
new=rankpairs-closed
assert len(D)==155 and len(seen)==26 and len(left)==129 and len(closed)==6 and len(new)==53
print('exact coverage:',len(D),'rank-six fiber branches,',len(seen),'excluded,',ncols,'columns;',len(left),'unresolved rank-six fiber branches;',len(closed),'rank pairs excluded completely;',len(new),'remaining rank pairs in',len({h for h,r in new}),'histograms')
(P/'fiber-closed-unresolved.json').write_text(json.dumps([[list(h),r,list(z)] for h,r,z in sorted(left)],separators=(',',':'))+'\n')
(P/'fiber-closed-ranks.json').write_text(json.dumps([[list(h),r] for h,r in sorted(new)],separators=(',',':'))+'\n')
