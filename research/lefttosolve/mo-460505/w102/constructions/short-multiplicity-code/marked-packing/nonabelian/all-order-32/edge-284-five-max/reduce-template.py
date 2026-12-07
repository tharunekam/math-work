from itertools import combinations,permutations
from pathlib import Path
import json
from collections import Counter
cs=json.loads(Path('five-max-284-light-arrangements.json').read_bytes())
V=list(combinations(range(5),2))
vperms=[[V.index(tuple(sorted(p[x] for x in e))) for e in V] for p in permutations(range(5))]
def raw(rows):
 h=[V.index(tuple(b[:2])) for b in rows];e=[]
 for i,j in combinations(range(len(rows)),2):
  if not set(rows[i][2:]).isdisjoint(rows[j][2:]):e.append((h[i],h[j]))
 return h,e
def key(rows):
 h,e=raw(rows)
 return min((tuple(sorted(p[x] for x in h)),tuple(sorted(tuple(sorted((p[i],p[j]))) for i,j in e))) for p in vperms)
reduced={}
for i,c in enumerate(cs):
 k=key(c['all_light_blocks'])
 if k not in reduced:
  reduced[k]={'blocks':c['all_light_blocks'],'templates':[]}
 reduced[k]['templates'].append(i)
out=list(reduced.values())
Path('five-max-284-reduced.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
with open('five-max-284-sign-input.txt','w') as f:
 for row in out:
  print(len(row['blocks']),*[p for b in row['blocks'] for p in b],file=f)
print(len(out),Counter(len(s['blocks']) for s in out))
