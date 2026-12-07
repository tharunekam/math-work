"""Exactly determinize the physical thirteen-site host homomorphism states on core words."""
from collections import Counter
from functools import lru_cache
from itertools import combinations
import json,sys
H=(300,312,593,579,1158,3139,4268,2384,4739,3340,4656,4768,3392)
FULL=(1<<13)-1
def bits(m):
 while m:
  b=m&-m;yield b.bit_length()-1;m^=b
def cmp(a,b):
 return (a[0]&b[0],a[1]&b[1],a[2]&b[2])==a
def maximal(tup):
 popped=sorted(set(tup),key=lambda s:sum(v.bit_count()for v in s),reverse=True);used=[]
 for p in popped:
  if not any(cmp(p,q)for q in used):used.append(p)
 return tuple(sorted(used))
def initials(e):
 vertices=sorted([v for v in range(6) if e>>v&1],key=lambda x:-sum((e>>((x+d)%6))&1 for d in (-1,1)))
 acc=set();mapping={}
 def assign(i,phase,ap):
  if i==len(vertices):
   if (e&64 and not ap[0]) or(e&128 and not ap[1]):return
   if e&192==192 and not any(H[x]&ap[1] for x in bits(ap[0])):return
   acc.add(phase);return
  v=vertices[i];avail=FULL
  for a in ((v-1)%6,(v+1)%6):
   if a in mapping:avail&=H[mapping[a]]
  for c in bits(avail):
   mapping[v]=c;ph=list(phase);n=list(ap)
   ph[v%3]&=H[c];n[v%2]&=H[c]
   if not e>>(6+v%2)&1 or n[v%2]:
    assign(i+1,tuple(ph),n)
  mapping.pop(v,None)
 assign(0,(FULL,)*3,(FULL,)*2)
 return maximal(acc)
@lru_cache(maxsize=100000)
def advance(S,c):
 q=(c+1)%3
 out=set()
 for state in S:
  for x in bits(state[c]):
   u=list(state);u[q]&=H[x];out.add(tuple(u))
 return maximal(out)
def state_graph(e):
 start=initials(e);todo=[start];states={start:0};edges=[]
 for S in todo:
  nxt=[]
  for c in range(3):
   u=advance(S,c)
   if u not in states:states[u]=len(todo);todo.append(u)
   nxt.append(states[u])
  edges.append(nxt)
 empty=states.get(())
 assert empty is not None
 return edges,empty,len(start)


def sub(a,b):
 it=iter(b);return all(x in it for x in a)


def basis(T,empty):
 memo={empty:((),)}
 def solve(s):
  if s in memo:return memo[s]
  possible=sorted({(c,)+tail for c,z in enumerate(T[s])if z!=s for tail in solve(z)},key=lambda w:(len(w),w))
  use=[]
  for w in possible:
   if not any(sub(q,w) for q in use):use.append(w)
  memo[s]=tuple(use);return memo[s]
 return solve(0)


def evaluate(T,empty,word):
 s=0
 for c in word:s=T[s][c]
 return s!=empty


def count(T,empty,N):
 from collections import Counter
 def blocks(main,seq):
  for c in seq:
   a=main.copy()
   for s,n in main.items():
    j=T[s][c]
    if j!=empty:a[j]+=n
   main=a
  return main
 v=Counter({0:1});a=[]
 for _ in range(N):
  a.append(sum(blocks(v,(0,1)).values()))
  v=blocks(v,(0,1,2))
 return a


def run():
 from pathlib import Path
 base=Path(__file__).resolve().parent
 cert=json.loads((base/'all-index-exterior-replay.json').read_bytes())
 assert list(H)==[300,312,593,579,1158,3139,4268,2384,4739,3340,4656,4768,3392]
 phi=[0,1,10,2,3,5,4,9]
 assert all(H[phi[i]]>>phi[j]&1 for i in range(8) for j in range(8) if 3<=(i-j)%8<=5)
 difficult=set(int(e)for e,x in cert['classification_by_mask'].items()if x in ('3','4'))
 tables={};words={};roots={};out_counts=[221*4*8**k for k in range(45)]
 for e in sorted(difficult):
  T,empty,states0=state_graph(e);tables[e]=(T,empty)
  words[e]=basis(T,empty)
  assert all(not evaluate(T,empty,w) and all(evaluate(T,empty,w[:j]+w[j+1:]) for j in range(len(w)))for w in words[e])
  a=count(T,empty,len(out_counts));out_counts=[x+y for x,y in zip(out_counts,a)]
  roots[e]=[states0,len(T),len(words[e])]

 minimal=sorted([(e,w) for e in difficult for w in words[e] if all(
           e^(1<<j) not in difficult or evaluate(*tables[e^(1<<j)],w)
           for j in range(8) if e>>j&1)])
 return dict(difficult_exterior=list(sorted(difficult)),positive_counts=out_counts,
        per_exterior_states=roots,all_minimal_exclusions=minimal,transition_tables=tables)
if __name__=='__main__':print(json.dumps(run(),separators=(',',':')))
