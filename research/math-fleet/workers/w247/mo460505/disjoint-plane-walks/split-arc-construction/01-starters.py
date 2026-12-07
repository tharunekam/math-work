from itertools import combinations
from pathlib import Path
import json
F=range(13)
def dev(row,t):return tuple(sorted((x+t)%13 for x in row))
tr={min(dev(r,t) for t in F) for r in combinations(F,3)}
Ss=[]
for a,b in combinations(sorted(tr),2):
 S=sorted({dev(r,t) for r in (a,b) for t in F})
 if len({p for r in S for p in combinations(r,2)})==78:Ss.append(S)
def mul(T,m):return tuple(sorted(tuple(sorted(x*m%13 for x in r)) for r in T))
def code(p):return tuple(sorted(tuple(sorted(v)) for v in p))
S=min(tuple(x) for x in Ss)
stab=[m for m in range(1,13) if mul(S,m)==S];assert sorted({mul(S,m) for m in range(1,13)})==sorted(tuple(s) for s in Ss)
old=[]
def grow(left,used,pairs):
 if not left:old.append(code(pairs));return
 a=left[0]
 for b in left[1:]:
  dist=min((b-a)%13,(a-b)%13)
  if not used&(1<<dist):grow([x for x in left[1:] if x!=b],used|(1<<dist),pairs+[(a,b)])
grow(list(range(1,13)),0,[])
starters=sorted({min(mul(t,m) for m in stab) for t in old})
print('cyclic-S',len(Ss),'stabilizer',stab,'labelled starters',len(old),'relative starters',len(starters))
Path('c13-starter-inventory.json').write_text(json.dumps(dict(S=S,starters=starters)))
