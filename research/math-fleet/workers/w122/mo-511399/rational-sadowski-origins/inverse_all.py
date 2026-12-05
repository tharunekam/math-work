from pathlib import Path
from fractions import Fraction as Q
from inverse import all_t,solv
from rational import previous
import json
p=Path(__file__).resolve().parent
rows=[]
for k in sorted(previous()):
    for t,s in all_t((Q(0),k,Q(1))):
        b=12*t+7;c=12*t*t+19*t+8
        if b*c!=0 and len({-b,-c,-b*c})==3:
            rows.append([str(k),str(t),str(s)])
(p/'inverse-all.json').write_text(json.dumps(dict(crossratios=len(previous()),cubic_ratios=solv.cache_info().currsize,parameters=rows),indent=2)+'\n')
print(len(previous()),len(rows),[v[1] for v in rows],flush=True)
