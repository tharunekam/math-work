"""Repair near returns on actual acyclic cap paths by replacing neutral groups in the period."""
import argparse,collections,functools,json,random,time
from pathlib import Path
from search_cap import HERE,tile_library
from verify_orbit import certify

def masks(q,es):
    mo=mi=0
    for a,b in es:
        u=1<<(a%q);v=1<<(b%q)
        if mo&u or mi&v:return None
        mo|=u;mi|=v
        for z in range(a-q,-1,-q):mo|=1<<(q+z)
        for z in range(b-q,-1,-q):mi|=1<<(q+z)
    return mo,mi

def main():
 a=argparse.ArgumentParser();a.add_argument('file');a.add_argument('--seconds',type=float,default=120);a.add_argument('--seed',type=int,default=17);a.add_argument('--nodes',type=int,default=800);a.add_argument('--r',type=int,default=32);a.add_argument('--k',type=int,default=5);a.add_argument('--drop',type=int,default=5);v=a.parse_args();rng=random.Random(v.seed);T=[];start=time.monotonic()
 for den,lib in [(1,tile_library(v.r,v.k)),(2,[t for t in json.loads((HERE/'fullodd63.json').read_text())if len(t)<=8])]:
  for t in lib:
   R=abs(t[-1]);
   for s in (-1,1):T.append(tuple(((R+s*d)//den,(R-s*d)//den)for d in t))
 jobs=[]
 for line in Path(v.file).read_text().splitlines():
  f,*sections=line.split('|');q,B,s,d,lo,hi,n,*edges=map(int,f.split());P=list(zip(edges[::2],edges[1::2]));assert len(P)==n;M=lo+(hi<<64);o=i=(1<<q)-1
  for x in range((M.bit_length()+1)//2):
   if M>>(2*x)&1:o|=1<<(q+x)
   if M>>(2*x+1)&1:i|=1<<(q+x)
  seg=[]
  for t in sections:
   p=list(map(int,t.split()));es=list(zip(p[::2],p[1::2]));left=min(z for e in es for z in e);es=tuple((a-left+left%q,b-left+left%q)for a,b in es);m=masks(q,es)
   if m and not (m[0]&~o or m[1]&~i):seg.append((m[0],m[1],es))
  covered=[];best=100000
  for j in range(8):
   oo,ii=o,i;keep=[];rng.shuffle(seg)
   for a,b,e in seg:
    if not(a&~oo or b&~ii):oo^=a;ii^=b;keep.append((a,b,e))
   h=(oo&((1<<q)-1)).bit_count()
   if h<best:best=h;covered=keep
  if covered:jobs.append((best+rng.random()*2,q,B,s,P,o,i,covered))
 jobs.sort(key=lambda x:x[0]);stats=collections.Counter();best=False
 @functools.lru_cache(maxsize=4)
 def lib(q):
  res=[]
  for t in T:
   for x in range(q):
    es=tuple((a+x,b+x)for a,b in t);m=masks(q,es)
    if m:res.append((m[0],m[1],es))
  return res
 bins=collections.defaultdict(list)
 for j in jobs:bins[j[1]].append(j)
 # Reuse each quotient's projected catalogue across the most promising examples.
 qs=sorted(bins,key=lambda q:bins[q][0][0]+rng.random()*4)
 for q in qs:
  if time.monotonic()-start>v.seconds or best:break
  allrows=lib(q)
  for difficulty,_,B,s,P,o,i,keep in bins[q][:32]:
   if time.monotonic()-start>v.seconds or best:break
   for d in [0,1,2,3,v.drop]:
    keep2=keep.copy();rng.shuffle(keep2);keep2=keep2[min(d,len(keep2)):];O,I=o,i
    for oo,ii,ee in keep2:O^=oo;I^=ii
    cand=[r for r in allrows if not(r[0]&~O or r[1]&~I)];by=collections.defaultdict(list)
    for z,(oo,ii,es) in enumerate(cand):
     for side,M in [(0,oo),(1,ii)]:
      while M:b=M&-M;by[side,b].append(z);M^=b
    path=[];nodes=0
    def rec(O,I):
      nonlocal nodes,best
      nodes+=1
      if nodes>v.nodes:return False
      if not O and not I:
       per=[e for aa,bb,ee in keep2 for e in ee]+[e for z in path for e in cand[z][2]];cert=certify(B,q,s,P,per,True);stats[cert['status']]+=1
       if cert['status']!='VERIFIED':return False
       record={'base':B,'q':q,'sink':s,'prefix':P,'period':per,'windings':cert['windings_inward'],'verification':cert};
       with open(HERE/'capped-orbits.jsonl','a')as out:print(json.dumps(record),file=out)
       best=True;return True
      opts=None
      for k,M in ((0,O),(1,I)):
       while M:
        b=M&-M;M^=b;arr=[z for z in by[k,b] if not(cand[z][0]&~O or cand[z][1]&~I)]
        if not arr:return False
        if opts is None or len(arr)<len(opts):opts=arr
      for z in opts:
       oo,ii,es=cand[z];path.append(z)
       if rec(O^oo,I^ii):return True
       path.pop()
       if nodes>v.nodes:break
      return False
    rec(O,I);stats['cases']+=1;stats['nodes']+=nodes
    if best:break
 row={'source':v.file,'jobs':len(jobs),'best_initial_missing':int(jobs[0][0]) if jobs else None,'seconds':round(time.monotonic()-start,2),'stats':stats,'verified':best};line=json.dumps(row);print(line,flush=True)
 with open(HERE/'near-period-search.jsonl','a')as out:print(line,file=out)
if __name__=='__main__':main()
