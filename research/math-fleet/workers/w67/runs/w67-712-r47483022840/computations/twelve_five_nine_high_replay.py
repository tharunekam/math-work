"""Independent integer replay of the complete nine-high profile certificate corpus."""
from itertools import combinations, permutations
from pathlib import Path
import json
from hashlib import sha256
from math import comb
H=set(range(9)); L={9,10,11}; V=H|L
T=[frozenset(t) for t in combinations(sorted(V),3)]
P=[frozenset(t) for t in combinations(sorted(H),2)]
# Isomorphism orbit roster, encoded independently by edge strings.
ROSTER=[[''],['01'],['01 02','01 23'],['01 02 12','01 02 03','01 12 23','01 12 34','01 23 45'],['01 12 23 03','01 02 12 03','01 02 03 04','01 02 03 34','01 12 23 34','01 02 12 34','01 02 03 45','01 12 23 45','01 12 34 45','01 12 34 56','01 23 45 67']]
ROSTER=[[tuple(frozenset(map(int,e)) for e in g.split()) for g in gs] for gs in ROSTER]
for q,gs in enumerate(ROSTER):
 union=set()
 for g in gs:
  vertices=sorted(set().union(*g)) if g else []
  orbit=set()
  for p in permutations(range(8),len(vertices)):
   m=dict(zip(vertices,p)); orbit.add(frozenset(frozenset(m[v] for v in e) for e in g))
  assert union.isdisjoint(orbit); union|=orbit
 assert len(union)==comb(28,q)

def rows(z,c,q,g,extra):
 # Row representation: sparse integer coefficient dictionary, right side.
 r=[]
 def add(a,b):r.append(({i:k for i,k in enumerate(a) if k},b))
 def eq(a,b):add(a,b);add([-k for k in a],-b)
 for s in combinations(sorted(V),5):add([-int(t.issubset(s)) for t in T],-1)
 for p in P:add([-int(p<=t) for t in T],-2)
 for v in sorted(V):eq([int(v in t) for t in T],9 if v in L else 10)
 for l in sorted(L):
  for n,k in [(5,3),(6,6),(7,12),(8,20),(9,30)]:
   for S in combinations(sorted(H),n):
    s=set(S); add([-1 if t<=s else -k if l in t and t-{l}<=s else 0 for t in T],-k)
 eq([int(len(t&L)==2) for t in T],c)
 for l in [10,11]:add([-int(t&L=={l}) for t in T],-q)
 if extra is not None:
  assert (z,c,q)==(1,7,3) and g==ROSTER[3][4]
  for l,k in [(10,3),(11,4)]:eq([int(t&L=={l}) for t in T],k)
  for u,v,k in [(9,10,3),(9,11,2),(10,11,2)]:eq([int(t&L=={u,v}) for t in T],k)
  for v in sorted(H):add([int(v in t and t&L=={10}) for t in T],1)
  for p in P:eq([int(p<=t) for t in T],2+int(p==extra))
 f={}
 for n in range(4,10):
  for S in combinations(sorted(H),n):
   s=frozenset(S)
   if n==4:f[s]=int(all(not e<=s for e in g))
   else:
    total=sum(f[s-{v}] for v in s); f[s]=-(-total//(n-3))
    if f[s]:add([-int(t<=s) for t in T],-f[s])
 return r

# Exact expected shard roster. Last minimal matching case is split by excess-pair orbit.
expected={(z,c,q,i,None) for z in (0,1) for c in range(9-3*z,(27-3*z)//2+1) for q in range((27-2*c-3*z)//3+1) for i in range(len(ROSTER[q]))}
expected.remove((1,7,3,4,None)); expected|={(1,7,3,4,frozenset(e)) for e in [(0,1),(0,2),(0,6),(6,7)]}
seen=set(); nodes=leaves=0
for p in sorted(Path('.').glob('w67_low_certificate_*.json')):
 suffix=p.stem.removeprefix('w67_low_certificate_')
 extra=frozenset(map(int,suffix.split('-')[-1])) if suffix.startswith('1-7-3-4-') else None
 for z,c,q,i,trace in json.loads(p.read_text()):
  key=(z,c,q,i,extra);assert key in expected and key not in seen;seen.add(key)
  g=ROSTER[q][i];r=rows(z,c,q,g,extra)
  box={j:z for j,t in enumerate(T) if t==L}
  box.update({j:int(t-{9} in g) for j,t in enumerate(T) if t&L=={9}})
  it=iter(trace)
  def visit():
   global nodes,leaves
   nodes+=1; typ,data=next(it)
   if typ=='b':
    assert type(data)==int and 0<=data<len(T) and data not in box
    box[data]=0;visit();box[data]=1;visit();del box[data]
   else:
    assert typ=='d';leaves+=1; coeff=[0]*len(T);rhs=0
    for i,w in data:
     assert type(i)==type(w)==int and 0<=i<len(r) and w>=0
     a,b=r[i]; rhs+=w*b
     for j,k in a.items():coeff[j]+=w*k
    lower=sum(k*box[j] if j in box else min(0,k) for j,k in enumerate(coeff))
    assert lower>rhs,(key,lower,rhs)
  visit();assert next(it,None) is None
 print(p.name,sha256(p.read_bytes()).hexdigest(),flush=True)
assert seen==expected,(expected-seen,seen-expected)
print('complete independent integer replay',len(seen),'trees',nodes,'nodes',leaves,'leaves')
