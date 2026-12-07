from itertools import permutations,product,combinations
import numpy as np
N=729
V=np.array([[(i//3**j)%3 for j in range(6)] for i in range(N)],dtype=np.int16);P=3**np.arange(6,dtype=np.int16);add=((V[:,None,:]+V[None,:,:])%3)@P;neg=(-V%3)@P;pr=np.minimum(np.arange(N),neg)
def span(*vs):
 s={0}
 for v in vs:s={int(add[x,y]) for x in s for y in (0,v,neg[v])}
 return {int(pr[x]) for x in s if x}
def cap(S):
 return len(set(S))==len(S) and not any(int(pr[add[x,y]]) in S or int(pr[add[x,neg[y]]]) in S for x,y in combinations(S,2))
A=[1,3,9,27,81,int(add[13,neg[108]])];L0=13
assert span(*A[:3])&span(*A[3:])=={L0};assert len(span(*A))==121
ps=list(permutations(range(3)));edges={}
for i,j in combinations(range(6),2):
 same=[h for h in range(3) if ps[i][h]==ps[j][h]]
 if same:
  assert len(same)==1;h=same[0];edges[i,j]=(h,ps[i][h]+3)
assert len(edges)==9
choices={e:{int(add[x,y]) for x,y in product((A[i],neg[A[i]]),(A[j],neg[A[j]]))} for e,(i,j) in edges.items()}
print('A',A,'L0',L0,'perms',ps,'edges',edges,flush=True)
# fixed spanning tree rooted at identity permutation; first point is e6, since outside span A
order=[];seen={0}
while len(seen)<6:
 e=next(e for e in edges if len(set(e)&seen)==1);x,y=e if e[0] in seen else e[::-1];order.append((x,y,e));seen.add(y)
print('tree',order)
counts=[0]*5;survivors=[]
for steps in product(range(4),repeat=5):
 L=[None]*6;L[0]=243
 for (x,y,e),s in zip(order,steps):L[y]=int(add[L[x],sorted(choices[e])[s]])
 counts[0]+=1
 if any(int(add[L[j],neg[L[i]]]) not in choices[i,j] for i,j in edges):continue
 counts[1]+=1
 S=[int(pr[x]) for x in A+[L0]+L]
 if not cap(S):continue
 counts[2]+=1
 hs=[(span(*A[:3]),set(map(int,pr[A[:3]+[L0]]))),(span(*A[3:]),set(map(int,pr[A[3:]+[L0]])))]
 for (i,j),(h,k) in edges.items():
  hs.append((span(A[h],A[k],L[i]),set(map(int,pr[[A[h],A[k],L[i],L[j]]]))))
 if any(len(w)!=13 or w&set(S)!=m for w,m in hs):continue
 counts[3]+=1
 if any(w&z!=m&n or len(m&n)>1 for (w,m),(z,n) in combinations(hs,2)):continue
 counts[4]+=1;survivors.append(L)
print('COUNTS',counts,'survivors',len(survivors))
print('survivors',survivors[:20]);assert counts[0]==1024
for L in survivors:
 S=set(map(int,pr[A+[L0]+L]));Hs=[span(*A[:3]),span(*A[3:])]+[span(A[h],A[k],L[i]) for (i,j),(h,k) in edges.items()];F=set.union(*Hs)
 assert len(F)==112
 pp=[p for p in range(1,N) if pr[p]==p and p not in F]
 anchor=[p for p in pp if not any(int(pr[add[p,s]]) in F or int(pr[add[p,neg[s]]]) in F for s in S)]
 print('ANCHOR',len(pp),len(anchor),anchor)
