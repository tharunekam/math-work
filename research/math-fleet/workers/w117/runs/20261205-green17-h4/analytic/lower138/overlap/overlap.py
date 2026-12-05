"""Compare both forced eight-red 102-cell windows of a ten-red 139-cell interval."""
from pathlib import Path
from collections import Counter
import hashlib,json
d=Path(__file__).resolve().parent
R=[tuple(map(int,x.split())) for x in (d/'exact102-native.txt').read_text().splitlines()]
E={b+i for b in (0,17,34) for i in range(3)}
filtered=[r for r in R if not set(r)&E and sum(p<17 for p in r)==1 and sum(17<=p<34 for p in r)==1]
left=Counter(tuple(p-37 for p in r if 37<=p) for r in filtered)
right=Counter(tuple(64-q for q in reversed(t)) for t,n in left.items() for _ in range(n))
both=left.keys()&right.keys()
matches=[(l,r) for l in filtered for r in filtered if tuple(x-37 for x in l if 37<=x)==tuple(101-x for x in reversed(r) if 37<=x)] if both else []
print(json.dumps({'patterns':len(R),'selected':len(filtered),'left_center_patterns':len(left),'right_center_patterns':len(right),'common_center_patterns':len(both),'actual_prefix_suffix_pairs':sum(left[m]*right[m] for m in both),'examples':matches[:2],'source_sha256':hashlib.sha256((d/'exact102-native.txt').read_bytes()).hexdigest()},sort_keys=True))
