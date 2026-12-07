from pathlib import Path
import json,re,itertools,collections
catalog=json.loads(re.search(r'const designs=(.*)',(Path(__file__).resolve().parents[2] / 'local-lines.mjs').read_text())[1])
def autos(S):
 tbl=[[i if i==j else None for j in range(13)] for i in range(13)]
 for l in S:
  for i,j,k in itertools.permutations(l):tbl[i][j]=k
 res=[]
 for image in itertools.permutations(range(13),3):
  f={0:image[0],1:image[1],3:image[2]};good=True
  while good:
   old=len(f)
   for x,u in list(f.items()):
    for y,v in list(f.items()):
     ans=tbl[u][v]; z=tbl[x][y]
     if z in f:
      if ans!=f[z]:good=False;break
     elif ans in f.values():good=False;break
     else:f[z]=ans
    if not good:break
   if old==len(f):break
  if good:
   assert len(f)==13;res.append([f[i] for i in range(13)])
 return res
def orbs(g):
 out=[];mask=set(range(13))
 while mask:
  x=min(mask);a=[]
  while x in mask:a.append(x);mask.remove(x);x=g[x]
  out.append(a)
 return out
def key(S,m):return tuple(sorted(tuple(sorted(m*x%13 for x in line)) for line in S))
def admissible(S):
 by=[[] for j in range(13)]
 for i,L in enumerate(S):
  for j,M in enumerate(S[:i]):
   if not set(L).isdisjoint(M):continue
   z=(-2*(sum(L)+sum(M)))%13
   if z not in L+M:by[z].append((i,j))
 def has3(pairs):
  for a,b,c in itertools.combinations(pairs,3):
   if len(set(a+b+c))==6:return True
  return False
 return all(has3(v) for v in by)
target=orbs([3*x%13 for x in range(13)])[1:];out=[]
for kind,S in enumerate(catalog):
 auto=autos(S); print('cycle census',kind,sorted(collections.Counter(tuple(sorted(map(len,orbs(g)))) for g in auto).items()),flush=True); gs=[g for g in auto if sorted(map(len,orbs(g)))==[1,3,3,3,3]]
 seen=set(); all_classes=0
 for g in gs:
  oo=orbs(g);one=next(o[0] for o in oo if len(o)==1);triples=[o for o in oo if len(o)==3]
  for dest in itertools.permutations(target):
   for sh in itertools.product(range(3),repeat=4):
    f={one:0}
    for u,v,t in zip(triples,dest,sh):
     for i,x in enumerate(u):f[x]=v[(i+t)%3]
    lines=tuple(sorted(tuple(sorted(f[x] for x in r)) for r in S))
    if lines in seen:continue
    all_classes+=1
    ks=[key(lines,m) for m in range(1,13)];seen.update(ks);ks0=min(ks)
    if admissible(ks0):out.append([kind,ks0])
 print(kind,len(auto),len(gs),len(seen),all_classes,len([v for v in out if v[0]==kind]),flush=True)
Path('c3-double-split.json').write_text(json.dumps(out))
