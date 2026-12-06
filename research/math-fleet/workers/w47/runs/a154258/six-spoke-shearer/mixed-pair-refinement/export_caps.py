from rank_triples import *
from pathlib import Path
import json
from itertools import combinations
# Only exact complete-quotient caps already independently certified.
J=json.loads(Path('pair_cert_min.json').read_text())
for row in J['rows']:
 s=frozenset(row['S']); i=row['m']==3; a=list(R[s]);assert a[i]==row['old'];a[i]=row['new'];R[s]=tuple(a)
with open('new_caps.txt','w') as f:
 for s,a in sorted(R.items(),key=lambda x:sum(1<<V.index(q) for q in x[0])):print(sum(1<<V.index(q) for q in s),*a,file=f)
