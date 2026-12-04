import itertools,json,time,hashlib
def check(A):
 k=len(A);M=k*(k-1)+1;D=A[-1]-A[0]
 assert A==sorted(set(A)) and A[0]==0 and D<M
 ds={}
 for i in range(k):
  for j in range(i+1,k):
   d=A[j]-A[i]
   assert d not in ds
   ds[d]=(i,j)
 m=k*(k-1)//2
 C=[s for s in range(1,m+1) if s in ds and M-s in ds]
 H=[s for s in range(1,m+1) if s not in ds and M-s not in ds]
 assert len(C)==len(H)
 sums={}
 for i in range(k):
  for j in range(i,k):
   s=A[i]+A[j];assert s not in sums;sums[s]=(i,j)
 carries=[(sums[s],sums[s+M]) for s in sums if s+M in sums]
 q3=q4=0
 for P,Q in carries:
  assert max(A[i] for i in P)<min(A[j] for j in Q)
  support=set(P+Q)
  assert len(support) in (3,4)
  q3+=len(support)==3;q4+=len(support)==4
 for c,d in itertools.combinations(carries,2):
  assert len(set(c[0]+c[1])&set(d[0]+d[1]))<=2
 assert len(C)==2*q4+q3
 repeated=[(P[0] if P[0]==P[1] else Q[0]) for P,Q in carries if len(set(P+Q))==3]
 assert len(repeated)==len(set(repeated)) and q3<=k
 b=[k*x-i*M for i,x in enumerate(A)]
 delta=sum(h*(M-h) for h in H)-sum(c*(M-c) for c in C)
 lhs=12*(k*sum(x*x for x in b)-sum(b)**2)
 rhs=k*k*(k-1)**3*M+12*k*k*delta
 assert lhs==rhs
 return {'k':k,'M':M,'D':D,'g':M-D,'r':len(C),'q3':q3,'q4':q4,'double_classes':C,'empty_classes':H,'carries':[[[A[i] for i in P],[A[j] for j in Q]] for P,Q in carries],'quadratic_lhs':lhs,'quadratic_rhs':rhs}
out=[];total=0
for k,maxD in [(3,6),(4,12),(5,20),(6,30),(7,42),(8,45)]:
 count=0;maxr=0;t0=time.time()
 def gen(a,diffs):
  global count,maxr,total
  if len(a)==k:
   q=check(a);count+=1;total+=1;maxr=max(maxr,q['r']);return
  for x in range(a[-1]+1,maxD+1-(k-len(a)-1)):
   new=[x-y for y in a]
   if not any(d in diffs for d in new):gen(a+[x],diffs|set(new))
 gen([0],set())
 out.append({'k':k,'maximum_span':maxD,'rulers_checked':count,'max_r':maxr,'seconds':time.time()-t0})
examples=[check(a) for a in [[0,1,4,9,11],[0,1,10,12],[0,1,3,7,12,25],[0,1,3,7,12,20,30,44]]]
print(json.dumps({'scope':'All translated integer Sidon rulers in listed finite ranges; not an asymptotic proof.','total_rulers':total,'ranges':out,'examples':examples},indent=2))
