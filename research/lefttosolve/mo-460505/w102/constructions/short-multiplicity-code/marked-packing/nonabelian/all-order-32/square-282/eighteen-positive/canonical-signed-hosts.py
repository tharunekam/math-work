"""Identify the same signed dependency subsystem across distinct maximum-omission cases."""
from itertools import permutations,combinations
import json
from pathlib import Path
def canonical(blocks):
 M=[tuple(x for x in b if x<5)for b in blocks]
 light=[set(b)-set(h)for b,h in zip(blocks,M)]
 common=[(i,j)for i,j in combinations(range(len(M)),2)if light[i]&light[j]]
 def key(p):
  hs=[tuple(sorted(p[i]for i in h))for h in M]
  return tuple(sorted(hs)),tuple(sorted(tuple(sorted((hs[i],hs[j])))for i,j in common))
 return min(map(key,permutations(range(5))))
if __name__=='__main__':
 rows=json.loads(Path('signed-host-layouts.json').read_text());res={}
 for j,row in enumerate(rows):
  key=canonical(row['blocks']);res.setdefault(key,dict(blocks=row['blocks'],layouts=[]))['layouts'].append(j)
 L=list(res.values());Path('signed-subsystems.json').write_text(json.dumps(L,separators=(',',':'))+'\n')
 with open('unique-signed-hosts.txt','w')as out:
  for q in L:print(len(q['blocks']),*(x for r in q['blocks']for x in r),file=out)
 print('canonical subsystems',len(L),'raw layout types',len(rows))
