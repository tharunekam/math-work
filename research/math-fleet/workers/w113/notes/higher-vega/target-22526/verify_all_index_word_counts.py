from verify_partial_exterior_words import *
from collections import deque
from math import comb
def transfer(E,forbidden):
 P={w for w,m in forbidden if E&m==m}
 P=tuple(sorted(w for w in P if not any(z!=w and subseq(z,w)for z in P)))
 if not P:return ({():{():8}},{():4},(),0,0)
 def step(state,c):
  s=tuple(k+(w[k]==c) for w,k in zip(P,state))
  return None if any(k==len(w)for w,k in zip(P,s))else s
 def blocks(state,letters):
  t=Counter({state:1})
  for c in letters:
   u=t.copy()
   for z,n in t.items():
    b=step(z,c)
    if b is not None:u[b]+=n
   t=u
  return dict(t)
 zero=tuple(0 for _ in P);todo=[zero];T={};end={}
 while todo:
  s=todo.pop()
  if s in T:continue
  T[s]=blocks(s,(0,1,2));end[s]=sum(blocks(s,(0,1)).values())
  assert all(z==s or sum(z)>sum(s)for z in T[s])
  todo.extend(z for z in T[s]if z not in T)
 return T,end,zero,len(P),max(sum(s)for s in T)
def per(E,f,N):
 T,end,z,k,h=transfer(E,f)
 v={z:1};a=[]
 for i in range(1,N+1):
  a.append(sum(c*end[z]for z,c in v.items()))
  new=Counter()
  for z,c in v.items():
   for y,b in T[z].items():new[y]+=c*b
  v=new
 return a,len(T),set(t[s]for s,t in T.items()),k,h
def formula(i,ordinary):
 if ordinary:
  value=506*8**i+3*(5*i-2)*4**i-6*i*(i-1)*2**i+12
  assert value%4==0
  return value//4
 value=884*8**i+(51*i*i+73*i+108)*4**i-(i**4-3*i*i-94*i+32)*2**i+64
 assert value%8==0
 return value//8


def verify_counts():
 result={}
 for ordinary in (False,True):
  f=base_obstructions(ordinary)
  roots=([8]+[4]*2+[2]*3+[1]) if ordinary else ([8]+[4]*3+[2]*5+[1])
  n=len(roots)
  vals=[0]*(n+10)
  states=0
  for e in range(256):
   T,v,z,_,_=transfer(e,f)
   states+=len(T)
   # This verifies the recurrence at every start state, including every late reached prefix.
   for r in roots:
    v={s:sum(c*v[t] for t,c in tr.items())-r*v[s] for s,tr in T.items()}
   assert all(not a for a in v.values())
   a,_,_,_,_=per(e,f,len(vals))
   vals=[b+c for b,c in zip(vals,a)]
  assert vals==[formula(i,ordinary)for i in range(1,len(vals)+1)]
  # The formula is the sum of polynomials in i times 1^i, 2^i, 4^i, 8^i of degrees
  # strictly smaller than their stated multiplicities, so the same recurrence annihilates it.
  result['ordinary' if ordinary else 'Andrasfai']=dict(total_states=states,annihilator_roots=roots,
   initial_counts=vals[:n],additional_direct_terms=vals[n:])
 return result

if __name__=='__main__':
 print(json.dumps(verify_counts(),indent=2))
