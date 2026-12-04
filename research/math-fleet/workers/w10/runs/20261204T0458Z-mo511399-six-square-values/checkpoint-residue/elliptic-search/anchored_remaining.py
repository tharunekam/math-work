"""Recover only the previously skipped anchor pairs using the independent residue-CF method."""
from anchored_coeffs import alpha
from cf_residue import residue_bounded
from math import isqrt
from pathlib import Path
import json,sys
from itertools import combinations
base=json.loads(Path('anchored105-c1e50.json').read_text());params={tuple(r[:4]) for r in base['skipped']}
pins={p:set() for p in params}
for line in Path('inverse105-input.tsv').read_text().splitlines():
    a,b,c,k,*xs=map(int,line.split())
    for x,y in combinations(sorted(xs),2):
        if (a,b,x,y) in pins:pins[a,b,x,y].add(c)
low=int(base['low_exclusive']);high=int(base['upper_inclusive'])
hits={};completed=[];ctrl=0
for (a,b,x,y),control in sorted(pins.items()):
    fx,fy=alpha(a,b,x),alpha(a,b,y)
    D=x*y*fx*fy;N=(y-x)**2;accepted=set()
    for U,V in residue_bounded(D,N,2*x*y*high+x+y):
        if V%2 or U<=x+y or (U-x-y)%(2*x*y):continue
        c=(U-x-y)//(2*x*y)
        if (c*x+1)%fx or (c*y+1)%fy:continue
        if isqrt((c*x+1)//fx)**2!=(c*x+1)//fx or isqrt((c*y+1)//fy)**2!=(c*y+1)//fy:continue
        accepted.add(c)
    assert control<=accepted,(a,b,x,y,control-accepted);ctrl+=len(control)
    for c in accepted:
        if max(low,b)<c<=high:hits.setdefault((a,b,c),set()).update([x,y])
    completed.append([a,b,x,y,len(accepted)])
with open('anchored105-extra.tsv','w') as out:
    for (a,b,c),xs in sorted(hits.items()):print(a,b,c,len(xs),*sorted(xs),file=out)
Path('anchored105-extra.json').write_text(json.dumps({'controls_recovered':ctrl,'completed':completed,'new_in_systems':len(hits),'three_or_more_in_systems':sum(len(v)>=3 for v in hits.values())})+'\n')
print('previously omitted',len(params),'now complete',len(completed),'control checks',ctrl,'candidates',len(hits))
