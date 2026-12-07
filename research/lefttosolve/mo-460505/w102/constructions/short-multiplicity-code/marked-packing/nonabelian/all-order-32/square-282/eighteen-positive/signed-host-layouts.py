"""Exhaust the signed quadrangles on five maxima and thirteen weight-one marks."""
from collections import Counter
from functools import lru_cache
from itertools import combinations,permutations
from pathlib import Path
import json
P=tuple(combinations(range(5),2))
def perms(groups):
 allgroups=set(groups)
 for p in permutations(range(5)):
  imgs=[tuple(sorted(p[x]for x in G))for G in groups]
  if set(imgs)==allgroups:yield tuple(groups.index(g)for g in imgs)
def supported(groups,F,rows,miss):
 free=[g for j,g in enumerate(groups)if j not in F]
 seen=[0]*13;used=[0]*13
 for ids in rows:
  M=sum(1<<j for j in ids if j<5)
  for l in ids:
   if l<5:continue
   assert not seen[l-5]&M;seen[l-5]|=M;used[l-5]+=1
 lim=[2-int(v in miss)for v in range(5)]
 @lru_cache(None)
 def demands(rest,cap):
  if not rest:return True
  nxt=rest[0];k,S=nxt
  for picked in combinations([j for j in range(5)if not(S>>j&1)and cap[j]],k):
   n=tuple(c-int(i in picked)for i,c in enumerate(cap))
   if demands(rest[1:],n):return True
  return False
 def go(idx):
  need=[(max(0,2-s.bit_count()+u),s)for s,u in zip(seen,used)]
  if sum(k for k,s in need)>sum(lim)+len(free)-idx:return False
  if idx==len(free):
   return demands(tuple(sorted((e for e in need if e[0]),key=lambda e:(e[0]-(5-e[1].bit_count())),reverse=True)),tuple(lim))
  m=sum(1<<v for v in free[idx]);past=set()
  for l,s in enumerate(seen):
   key=s,used[l]
   if s&m or key in past:continue
   past.add(key);seen[l]|=m;used[l]+=1;res=go(idx+1);used[l]-=1;seen[l]=s
   if res:return True
  return go(idx+1)
 return go(0)
def case(name,groups,omit):
 ps=list(perms(groups));out=[];raw=Counter()
 minnum=6 if name=='pairs'else len(groups)
 for n in range(minnum,len(groups)+1):
  for F in combinations(range(len(groups)),n):
   F=set(F)
   orbits=[tuple(sorted(p[i]for i in F))for p in ps]
   if tuple(sorted(F))!=min(orbits):continue
   stabs=[p for p in ps if {p[i]for i in F}==F]
   links=[(i,j)for i,j in combinations(sorted(F),2)if not set(groups[i])&set(groups[j])]
   for mask in range(1<<len(links)):
    E=tuple(e for i,e in enumerate(links)if(mask>>i)&1)
    if any(sum(i in e for e in E)>4-len(groups[i])for i in F):continue
    if E!=min(tuple(sorted(tuple(sorted((p[a],p[b])))for a,b in E))for p in stabs):continue
    rows={i:list(groups[i])for i in sorted(F)};nextid=5
    for a,b in E:rows[a].append(nextid);rows[b].append(nextid);nextid+=1
    for k,g in rows.items():
     while len(g)<4:g.append(nextid);nextid+=1
    if nextid>18:continue
    raw[n]+=1
    if supported(groups,F,list(rows.values()),omit):out.append(dict(case=name,blocks=list(rows.values()),edges=E,indices=sorted(F)))
 print(name,'tested',dict(raw),'feasible',dict(Counter(len(r['blocks'])for r in out)),flush=True)
 return out
if __name__=='__main__':
 groups=list(P);out=case('pairs',groups,set())
 out+=case('miss',groups[1:],set(groups[0]))
 out+=case('triple',[p for p in P if not set(p)<={0,1,2}]+[(0,1,2)],set())
 Path('signed-host-layouts.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
 with open('signed-host-input.txt','w')as f:
  for t in out:print(len(t['blocks']),*(v for q in t['blocks']for v in q),file=f)
