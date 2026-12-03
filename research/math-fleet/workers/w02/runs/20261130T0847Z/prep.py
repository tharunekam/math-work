from itertools import combinations
from collections import Counter
E=[(0,1),(0,4),(0,6),(0,9),(0,12),(0,13),(0,18),(0,19),(1,2),(1,5),(1,7),(1,16),(1,17),(2,3),(2,6),(2,8),(2,12),(2,14),(2,18),(2,20),(3,4),(3,7),(3,9),(3,13),(3,16),(3,19),(4,5),(4,8),(4,14),(4,17),(4,20),(5,10),(5,11),(5,12),(5,13),(5,15),(6,10),(6,15),(6,16),(6,17),(7,10),(7,11),(7,12),(7,14),(7,15),(8,10),(8,13),(8,15),(8,16),(9,10),(9,14),(9,15),(9,17),(10,18),(10,19),(10,20),(11,16),(11,17),(11,18),(11,19),(11,20),(12,21),(13,21),(14,21),(15,21),(16,21),(17,21),(18,21),(19,21),(20,21)]
n=22; A=[0]*n
for u,v in E:A[u]|=1<<v;A[v]|=1<<u
cycles=[vs for vs in combinations(range(n),5) if all((A[v]&sum(1<<x for x in vs)).bit_count()==2 for v in vs)]
assert len(cycles)==600
S=set(); P=set(); targetlist=[]
for vs in cycles:
 cm=sum(1<<v for v in vs);ss=[1<<v for v in vs];ps=sorted(A[v]&cm for v in vs);states=[];mark=[]
 for v in range(n):
  if cm>>v&1:mark.append(len(states));states.append((v,-1));continue
  m=A[v]&cm;opts=[0] if not m else ss if m.bit_count()==1 else ps;mark.append(len(states)+opts.index(m));states.extend((v,o) for o in opts)
 marked={i:v for v,i in enumerate(mark)}; masks=[0]*len(states); edges=[]
 for i,(u,x) in enumerate(states):
  for j,(v,y) in enumerate(states[:i]):
   adj=(A[u]>>v&1 if y==-1 else y>>u&1) if x==-1 else (x>>v&1 if y==-1 else (A[u]>>v&1 and not x&y))
   if adj:
    edges.append((i,j))
    if j in marked:masks[i]|=1<<marked[j]
    if i in marked:masks[j]|=1<<marked[i]
 for i,m in enumerate(masks):
  if i not in marked and m.bit_count()>=5:S.add(m)
 for i,j in edges:
  if i not in marked and j not in marked and min(masks[i].bit_count(),masks[j].bit_count())>=4:P.add(tuple(sorted((masks[i],masks[j]))))
 targetlist.append((states,mark,edges))
M=[]
for x in sorted(S,key=lambda x:-x.bit_count()):
 if not any(x&y==x for y in M):M.append(x)
# Domination for pairs (both coordinates larger, either order).
Q=[]
for x,y in sorted(P,key=lambda p:-sum(x.bit_count() for x in p)):
 if not any((x&a==x and y&b==y) or (x&b==x and y&a==y) for a,b in Q):Q.append((x,y))
print('cycles',len(cycles),'masks',len(S),len(M),'pairs',len(P),len(Q))
with open('/tmp/w02-review/input.txt','w') as f:
 print(*A,file=f);print(len(M),*M,file=f);print(len(Q),file=f)
 for x,y in Q:print(x,y,file=f)
with open('/tmp/w02-review/targets.txt','w') as f:
 print(len(targetlist),file=f)
 for states,mark,edges in targetlist:
  print(len(states),len(edges),*mark,file=f)
  for i,j in edges:print(i,j,file=f)
