from itertools import product, combinations
from collections import Counter
import networkx as nx
prism=nx.circular_ladder_graph(5)
mobius=nx.cycle_graph(10)
mobius.add_edges_from((i,i+5) for i in range(5))
P=[x for x in product(range(3),repeat=4) if next((i for i in x if i),0)==1]
def norm(x):return tuple((i*next(i for i in x if i))%3 for i in x)
def line(x,y):return [x,y,norm(tuple((a+b)%3 for a,b in zip(x,y))),norm(tuple((a-b)%3 for a,b in zip(x,y)))]
axes=[tuple(int(i==j) for i in range(4)) for j in range(4)]
def extend(S,rest):
 if len(S)==10:yield S;return
 forb={z for x,y in combinations(S,2) for z in line(x,y)[2:]}
 rest=[x for x in rest if x not in forb]
 for i,x in enumerate(rest):
  if len(rest)-i+len(S)<10:break
  yield from extend(S+[x],rest[i+1:])
allcaps=list(extend(axes,[p for p in P if p not in axes]));print('caps',len(allcaps))
for S in allcaps:
 N=[x for x in P if x not in S]; E=[]
 for i,j in combinations(range(10),2):
  u,v=line(S[i],S[j])[2:];E.append((i,j,(1<<N.index(u))|(1<<N.index(v))))
 by=[[] for _ in N]
 for i,j,m in E:
  for k in range(30):
   if m>>k&1:by[k].append((i,j,m))
 sol=[]
 def dfs(M,chosen):
  if not M:sol.append(chosen);return
  k=min((k for k in range(30) if M>>k&1),key=lambda k:sum(m&M==m for _,_,m in by[k]))
  for i,j,m in by[k]:
   if M&m==m:dfs(M^m,chosen+[(i,j)])
 dfs((1<<30)-1,[])
 stats=Counter()
 for e in sol:
  A=[set() for _ in range(10)]
  for i,j in e:A[i].add(j);A[j].add(i)
  assert all(len(a)==3 for a in A)
  # count 4 cycles by opposite vertex pairs
  n4=sum(len(A[i]&A[j])*(len(A[i]&A[j])-1)//2 for i,j in combinations(range(10),2))//2
  assert n4==5
  g=nx.Graph(e)
  if nx.is_isomorphic(g,prism):stats['prism']+=1
  elif nx.is_isomorphic(g,mobius):stats['mobius']+=1
  else:raise AssertionError('unclassified graph')
 assert stats==Counter(prism=144,mobius=144)
 print(len(sol),sorted(stats.items()))
