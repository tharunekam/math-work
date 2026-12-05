"""Independent nauty validation of the two-extendible-deletions exclusion.
Reconstruct the 7344 candidate markings, canonize the role-colored common
cores directly, close each link set under verified generators of the entire
colored core automorphism group, and test every possible shared-neighbor set.
"""
import argparse,collections,functools,gzip,hashlib,itertools,json,time
from pathlib import Path
import pynauty
def bits(x):
 while x:
  s=x&-x;yield s.bit_length()-1;x-=s
@functools.lru_cache(None)
def rows(n,k):return list(itertools.combinations(range(n),k))
@functools.lru_cache(None)
def ordinals(n,k):return {a:i for i,a in enumerate(rows(n,k))}
def mask(n,k,H,pi):return sum(1<<ordinals(n,k)[tuple(sorted(pi[x] for x in e))] for e in H)
def graph(K,ab,c,x):
 m=len(K);inc=[[] for _ in range(17)]
 for i,T in enumerate(K):
  for z in T:inc[z].append(17+i)
 v=set(range(17));cells=[set(ab),{c},{x},v-set(ab)-{c,x},set(range(17,17+m))]
 return pynauty.Graph(17+m,adjacency_dict=dict(enumerate(inc+list(K))),vertex_coloring=cells)
def canonical(K,ab,c,x):
 g=graph(K,ab,c,x);pi=[0]*17;order=[i for i in pynauty.canon_label(g) if i<17];assert sorted(order)==list(range(17))
 for j,v in enumerate(order):pi[v]=j
 return (mask(17,3,K,pi),tuple(sorted(pi[a] for a in ab)),pi[c],pi[x]),pi
def main():
 p=argparse.ArgumentParser();p.add_argument('roster',type=Path);p.add_argument('marks',type=Path);p.add_argument('out',type=Path);args=p.parse_args()
 z=gzip.decompress(args.roster.read_bytes());assert hashlib.sha256(z).hexdigest()=='c8d03e2005eed1fcc5617f7c6305da317696f1e072eac743dc8cdcba59426257'
 inp=json.loads(args.marks.read_bytes());assert len(inp)==7344
 P=[int.from_bytes(z[i:i+102],'little') for i in range(0,len(z),102)];T=rows(18,3);cod=rows(17,2)
 groups=collections.defaultdict(lambda:[set(),set()])
 for row,e,f,w in inp:
  ht=P[row]^(1<<e);assert ht.bit_count()==484 and not ((ht>>f)&1)
  ab=set(T[e])&set(T[f]);assert len(ab)==2
  c,=set(T[e])-ab;x,=set(T[f])-ab
  def drop(t):return tuple(i-(i>w) for i in t if i!=w)
  K=[drop(T[i]) for i in bits(ht) if w not in T[i]]
  L=[drop(T[i]) for i in bits(ht) if w in T[i]]
  if not 394<=len(K)<=411:continue
  fit=lambda u:u-(u>w)
  assert w not in ab|{c,x}
  for flip,(u,v) in enumerate(((c,x),(x,c))):
   key,pi=canonical(K,drop(tuple(ab)),fit(u),fit(v))
   groups[key][flip].add(mask(17,2,L,pi))
 sets=collections.defaultdict(list)
 for k in (8,9,10):
  sets[k]=[(sum(1<<i for i in C),sum(1<<ordinals(17,2)[(a,b)] for a,b in itertools.combinations(C,2))) for C in itertools.combinations(range(17),k)]
 data={'matched':0,'combinations':0,'below_degree':0,'forced_incompatible':0,'shared_subsets_checked':0,'solutions':0}
 ledger=[]
 for key,(left,right) in groups.items():
  if not left or not right:continue
  km,ab,c,x=key;E=[rows(17,3)[i] for i in bits(km)];k=len(E)-394;assert 0<=k<=17
  g=graph(E,ab,c,x);gens=[p[:17] for p in pynauty.autgrp(g)[0]]
  transforms=[]
  for perm in gens:
   assert sorted(perm)==list(range(17)) and set(perm[i] for i in ab)==set(ab) and perm[c]==c and perm[x]==x and mask(17,3,E,perm)==km
   transforms.append([1<<ordinals(17,2)[tuple(sorted((perm[i],perm[j])))] for i,j in cod])
  def span(seeds):
   seen=set(seeds);queue=list(seen)
   for s in queue:
    for lub in transforms:
     out=sum(lub[i] for i in bits(s))
     if out not in seen:seen.add(out);queue.append(out)
   return seen
  left,right=span(left),span(right);dk=[sum(i in T for T in E) for i in range(17)]
  stars=[sum(1<<j for j,q in enumerate(cod) if i in q) for i in range(17)]
  data['matched']+=1
  if k not in sets:
   sets[k]=[(sum(1<<i for i in C),sum(1<<ordinals(17,2)[(a,b)] for a,b in itertools.combinations(C,2))) for C in itertools.combinations(range(17),k)]
  for a in left:
   for b in right:
    data['combinations']+=1;d=[u+(s&a).bit_count()+(s&b).bit_count() for u,s in zip(dk,stars)]
    if min(d)<89:data['below_degree']+=1;continue
    must=sum(1<<i for i,v in enumerate(d) if v==89);positive=0
    for S,pairs in sets[k]:
     data['shared_subsets_checked']+=1
     if S&must==must and not (pairs&a&b):positive+=1
    if not positive:data['forced_incompatible']+=1
    data['solutions']+=positive
  ledger.append([format(km,'x'),ab,c,x,k,len(left),len(right)])
 args.out.write_text(json.dumps({'statistics':data,'core_ledger':sorted(ledger)},separators=(',',':'))+'\n');print(json.dumps(data))
if __name__=='__main__':main()
