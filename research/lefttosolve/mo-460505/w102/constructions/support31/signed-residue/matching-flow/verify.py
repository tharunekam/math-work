"""Exact independent column verifier: no optimizer, all Python integer arithmetic."""
from pathlib import Path
from itertools import product
from math import comb,prod
import json,hashlib,base64,gzip
P=Path(__file__).resolve().parent
data=json.loads(gzip.decompress(base64.b64decode((P/'certificates.json.gz.b64').read_text())))
H=data['prior']
assert hashlib.sha256((json.dumps(H,separators=(',',':'))+'\n').encode()).hexdigest()=='28781c4eb02ebe200d038b3b6b42890fc51df69db5b10d071f5d1c37f85e98f4'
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
D=set();rankconf=[]
for h,r in H:
 w,s,pos,neg,a,b,lo,hi=info(h)
 assert lo<=r<=hi
 D.add((tuple(h),r))
seen=set();ncols=0
for stage,cert in [(stage,c) for stage,cs in enumerate(data['stages'],1) for c in cs]:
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
 # Each matching type is an unordered partition of four labeled positions.
 from collections import Counter
 pats=[]; ml=[]; flowbounds=[]; zcols=[]; ps=pairs(n)
 for t,l in zip(fourth,L):
  labels=[i for i,k in enumerate(t) for _ in range(k)]
  types=Counter()
  for j in (1,2,3):
   k,m=[u for u in (1,2,3) if u!=j]
   p=tuple(sorted((labels[0],labels[j])));q=tuple(sorted((labels[k],labels[m])))
   types[tuple(sorted((p,q)))]+=1
  for (p,q),m in sorted(types.items()):
   idx=len(pats);pats.append((t,p,q,m))
   zcols.extend((idx,kind) for kind in range(2 if p==q else 3))
   for fac in (1,2):
    coeff=[(li+(fac-1)*min(li,4)) if pair in (p,q) else 0 for pair,li in zip(ps,l)]
    ml.append((t,fac*m,coeff))
   for pair in sorted({p,q}):
    li=l[ps.index(pair)]
    flowbounds.extend([(idx,pair,False,li),(idx,pair,True,min(li,4))])
 for pair in ps:flowbounds.extend([(None,pair,False,14),(None,pair,True,4)])
 extra=[(pair,cl,s[cl]-pair.count(cl),hosted) for pair in ps for cl in range(n) if s[cl]>=pair.count(cl) for hosted in (False,True)] if stage>=2 else []
 mac=[(i,j) for i in range(a+1) for j in range(b+1) if i+j>=4]
 rhs_eq=[pick(s,t)*(3**(7-sum(t))-1)//2 for t in terms]+[x*(1+3*y) for x,y in zip(S,W)]+[(3**(7-r)-1)//2]
 rhs_ub=pc(S)
 for t,l in zip(fourth,L):rhs_ub.extend([-13*pick(s,t),39*pick(s,t)+27*dot(l,pc(s))])
 rhs_ub.append(39*C(31,4)+27*14*C(31,2))
 # Strengthened missing-pair upper rows, after the old total upper row.
 L2=[[x+min(x,4) for x in l] for l in L]
 for t,l in zip(fourth,L2):rhs_ub.append(78*pick(s,t)+27*dot(l,pc(s)))
 rhs_ub.append(78*C(31,4)+27*18*C(31,2))
 for t,fac,l in ml:rhs_ub.append(13*fac*pick(s,t)+27*dot(l,pc(s)))
 mr=[K(a,i,0)*K(b,j,0) for i,j in mac]
 (rhs_eq if 2*r==a+b else rhs_ub).extend(mr)
 baseeq=len(rhs_eq);baseub=len(rhs_ub)
 rhs_eq.extend(-13*m*pick(s,t) for t,p,q,m in pats)
 rhs_ub.extend(cap*pc(s)[ps.index(pair)] for idx,pair,mixed,cap in flowbounds)
 rhs_ub.extend(0 if hosted else cap*pc(s)[ps.index(pair)] for pair,cl,cap,hosted in extra)
 # Host-column ordering from lexicographic lists of four class labels, not count-vector order.
 hosts=sorted(tuples([min(4,a) for a in S],4),key=lambda t:tuple(i for i,c in enumerate(t) for _ in range(c)))
 assert stage!=3 or r==6
 gcols=[(i,z) for i,c in enumerate(hosts) for z in tuples(c) if sum(z) in (0,1,2,4) and all(z[j+1]==c[j+1] for j in pos+neg)] if stage==3 else []
 gbaseeq=len(rhs_eq);gbaseub=len(rhs_ub)
 gne=len(hosts)+1+n if stage==3 else 0;gnu=2*len(ps)+n*n if stage==3 else 0
 rhs_eq.extend([0]*gne);rhs_ub.extend([0]*gnu)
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
  cu.extend(6*pick(x,t) for t in fourth)
  cu.append(6*C(sum(x),4))
  cu.extend(fac*pick(x,t) for t,fac,l in ml)
  mc=[2*(3**r*int((u,z)==(i,j))-K(a,i,u)*K(b,j,z)) for i,j in mac]
  (ce if 2*r==a+b else cu).extend(mc)
  ce.extend(-m*pick(x,t) for t,p,q,m in pats);cu.extend([0]*(len(flowbounds)+len(extra)))
  if stage==3:
   selected=int(u+z==0)
   ce.extend([0]*len(hosts)+[-selected*((weight-24)//3)]+[-selected*x[i]*(1+3*w[i]) for i in range(n)])
   outside=[a-b for a,b in zip(s,x)]
   for a1,a2 in zip(pc(x),pc(outside)):cu.extend([-selected*a1,-selected*a2])
   cu.extend(-selected*x[i]*outside[j] for i in range(n) for j in range(n))
  assert dot(v,ce+cu)>=0;nx+=1
 for c in tuples([min(4,a) for a in S],4):
  ce=[0]*len(terms)+list(c)+[0];cu=pc(c)
  for t,l in zip(fourth,L):
   host=int(c==(0,)+t);cu.extend([27*host,27*(dot(l,pc(c[1:]))-3*host)])
  cu.append(27*(14*C(4-c[0],2)-3*int(c[0]==0)))
  cu.extend(27*(dot(l,pc(c[1:]))-6*int(c==(0,)+t)) for t,l in zip(fourth,L2))
  cu.append(27*(18*C(4-c[0],2)-6*int(c[0]==0)))
  cu.extend(27*(dot(l,pc(c[1:]))-fac*int(c==(0,)+t)) for t,fac,l in ml)
  (ce if 2*r==a+b else cu).extend([0]*len(mac))
  ce.extend(27*m*int(c==(0,)+t) for t,p,q,m in pats)
  cu.extend(cap*pc(c[1:])[ps.index(pair)] for idx,pair,mixed,cap in flowbounds)
  cu.extend(pc(c[1:])[ps.index(pair)]*(-(s[cl]-c[cl+1]) if hosted else cap) for pair,cl,cap,hosted in extra)
  if stage==3:ce.extend([-int(hc==c) for hc in hosts]+[0]*(1+n));cu.extend([0]*gnu)
  assert dot(v,ce+cu)>=0;ny+=1
 for idx,kind in zcols:
  t,p,q,m=pats[idx]
  ce=[0]*baseeq+[27*int(i==idx) for i in range(len(pats))]
  cu=[0]*baseub
  for j,pair,mixed,cap in flowbounds:
   if j is not None and j!=idx:cu.append(0);continue
   if kind==0:cu.append(0 if mixed else int(p==pair)+int(q==pair))
   else:cu.append(int(pair==(p if kind==1 else q)))
  for pair,cl,cap,hosted in extra:
   if hosted:
    mult=0 if kind==0 else int(pair==(q if kind==1 else p))
   elif kind==0:mult=int(pair==p)+int(pair==q)
   else:mult=int(pair==(p if kind==1 else q))
   cu.append(mult*(t[cl]-pair.count(cl)))
  ce.extend([0]*gne);cu.extend([0]*gnu)
  assert dot(v,ce+cu)>=0
 nz=len(zcols)
 for i,z in gcols:
  c=hosts[i];inside=z[1:];outside=[a-b for a,b in zip(c[1:],inside)]
  ce=[0]*gbaseeq+[int(i==j) for j in range(len(hosts))]+[int(sum(z)==4)]+list(inside)
  cu=[0]*gbaseub
  for a1,a2 in zip(pc(inside),pc(outside)):cu.extend([a1,a2])
  cu.extend(inside[j]*outside[k] for j in range(n) for k in range(n))
  assert dot(v,ce+cu)>=0
 ng=len(gcols)
 assert ([nx,ny,nz,ng] if stage==3 else [nx,ny,nz])==cert['columns'];ncols+=nx+ny+nz+ng
 print('stage',stage,'exact',list(h),'rank',r,'columns',nx,ny,nz,ng,'rhs',cert['sum'])
left=D-seen;left_hist={h for h,r in left};assert len(D)==62 and len(seen)==14 and len(left)==48 and len(left_hist)==40
print('exact coverage: 62 prior rank pairs, 14 excluded rank pairs,',ncols,'columns;',len(left),'unresolved pairs in',len(left_hist),'histograms')
result=json.dumps([[list(h),r] for h,r in sorted(left)],separators=(',',':'))+'\n'
assert hashlib.sha256(result.encode()).hexdigest()=='d753022b0b2238285d0c288a372721e519c3b52a093209f3f78eb31b1a3f93f6'
(P/'frontier.json').write_text(result)
