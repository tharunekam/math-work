from domains import *
P7=[p for p in range(1,N7) if canon[p]==p]
def basis_rank(X):
 b={}
 for v in X:
  v=np.array(v,dtype=np.int16)%3
  for i in range(len(v)):
   if not v[i]:continue
   if i in b:v=(v-v[i]*b[i])%3
   else:b[i]=v*v[i]%3;break
 return len(b)
def cap(S):return all(not S.intersection(sec(a,b)) for a,b in combinations(S,2))
def model(L,owners):
 K=set(A)|set(L.values());own={};H={};marks={}
 if len(K)!=6+len(L) or not cap(K):return
 for e in D:
  a,b=map(A.__getitem__,e);ls=[L[i] for i in owners.get(e,[])];pts=[a,b]+ls
  for x,y in combinations(pts,2):
   for p in sec(x,y):
    if p in own and own[p]!=e:return
    own[p]=e
  if ls:H[e]=plane(a,b,ls[0]);marks[e]=set(pts)
 if any(len(h)!=13 or h&K!=marks[e] or any(own.get(p,e)!=e for p in h) for e,h in H.items()):return
 for e,f in combinations(H,2):
  x=H[e]&H[f]
  if len(x)>1:return
  marks[e]|=x;marks[f]|=x
 if any(len(q)>4 or not cap(q) for q in marks.values()):return
 return K,own,H,marks
def rows():
 for s,n in reps:
  groups=list(components(s));g=max(groups,key=len)
  if len(g)!=6:continue
  missing=next(i for i in s if i not in g)
  for R,roots,own in assignments(g):
   if roots is not None:continue
   v=V[list(R.values())]
   if any(nz[0]!=1 for j in range(6) if len(nz:=v[:,j][v[:,j]!=0])):continue
   L={i:int(canon[plus[N,r]]) for i,r in R.items()}
   ans=model(L,own)
   if ans is None:continue
   K,own1,H,marks=ans;F=set().union(*marks.values())|K
   print('BASE',s,g,missing,tuple(L.items()),flush=True)
   owners={e:[i for i in s if e in M[i]] for e in D}
   for p in P7:
    if p in F or p in own1 or any(p in h for h in H.values()) or any(F.intersection(sec(p,x)) for x in F):continue
    L2=L|{missing:p};ans2=model(L2,owners)
    if ans2 is None:continue
    K2,own2,H2,marks2=ans2;X=W[list(K2)];G=X.T@X%3;r=basis_rank(G)
    if r<=6:yield p,G,ans2

def ycand(K,own,H,marks):
 F=K|set().union(*marks.values());result=[]
 for p in P7:
  if p in K or p in own or any(F.intersection(sec(p,x)) for x in F if x!=p):continue
  if any(p in h and len(marks[e]|{p})>4 for e,h in H.items()):continue
  ok=True
  for i,a in enumerate(A):
   expect=next((e for e,h in H.items() if p in h and a in h),None)
   for x in sec(a,p):
    if x in F or any(x in h and e!=expect for e,h in H.items()):ok=False;break
    if x in own and own[x]!=expect:ok=False;break
   if not ok:break
  if ok:result.append(p)
 return result

def outer(X):return (X[:,:,None]*X[:,None,:])[:,np.triu_indices(7)[0],np.triu_indices(7)[1]]%3

def main():
 counts=Counter();sizes=Counter()
 for p,G,(K,own,H,marks) in rows():
  r=basis_rank(G);counts['rank'+str(r)]+=1;assert r in (5,6)
  fs=[f for f in P7 if not np.any(G@W[f]%3)];assert len(fs)==(3**(7-r)-1)//2
  C=ycand(K,own,H,marks);target=G[np.triu_indices(7)];ok=0
  for f in fs:
   Y=[y for y in C if W[y]@W[f]%3==0];counts['domains'+str(r)]+=1
   if len(Y)<7 or basis_rank(W[Y])<r:continue
   O=outer(W[Y]);br=basis_rank(O)
   if basis_rank(np.vstack((O,target)))!=br:continue
   ok+=1;sizes[(r,len(Y))]+=1
  counts['surv'+str(r)]+=bool(ok);counts['survdomains'+str(r)]+=ok
  print('ROW',p,r,len(C),ok,flush=True)
 print('COUNTS',dict(counts));print('SIZES',sorted(sizes.items()))
if __name__=='__main__':main()
