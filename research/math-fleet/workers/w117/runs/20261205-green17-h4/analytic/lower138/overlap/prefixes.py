"""Check all known eight-red prefixes against the forced border, one-red bands and original 139-cell progressions."""
from pathlib import Path
from collections import Counter
import itertools,json,hashlib
D=Path(__file__).resolve().parent
R=[tuple(map(int,x.split())) for x in (D/'exact102-native.txt').read_text().splitlines()]
assert len(R)==len(set(R))==3208
border={b+i for b in (0,17,34) for i in range(3)}
retained=[r for r in R if not set(r)&border and sum(x<17 for x in r)==1 and sum(17<=x<34 for x in r)==1]
blue=[{a+t*d for t in range(17)} for d in range(1,9) for a in range(139-16*d)]
red=[(a,a+d,a+2*d) for d in range(1,70) for a in range(139-2*d)]
def is_free(s):return not any(a in s and b in s and c in s for a,b,c in red)
nodes=Counter();primaries=[]
for r in retained:
 s=set(r); missing=[q for q in blue if not (s&q)]; surviving=0
 for i in range(105,119):
  for j in range(122,136):
   nodes['considered']+=1
   if i-105<j-122:continue
   nodes['ordered']+=1
   if any(i not in q and j not in q for q in missing):continue
   nodes['blue_hit']+=1;surviving+=1
   if is_free(s|{i,j}):nodes['valid']+=1
 if surviving:primaries.append((r,surviving))
print(json.dumps({'catalog_row_count':len(R),'prefix_count':len(retained),'right_band_completion_count':dict(nodes),'primary_prefixes_hitting_blue':len(primaries),'examples':primaries[:4],'input_sha256':hashlib.sha256((D/'exact102-native.txt').read_bytes()).hexdigest()},sort_keys=True))
