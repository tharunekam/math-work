"""Check whether the existing fixed-subset top proof covers smaller n directly.

This is a formalization-cost investigation, not a new full proof claim.
"""
import json
from pathlib import Path
from check import densities, check_box

results={n:{'tested':0,'failed':[]} for n in range(4,40)}
for g in range(2,40):
    ds,hs=densities(g)
    for n in range(max(4,g),40):
        for k in range(1,(n+1)//2+1):
            s=n-k
            if not (2*k-2<n and 34*(s-1)<31*(n-1)):
                continue
            row=results[n]
            row['tested']+=1
            method=check_box(g,k,n,n,ds,hs)
            if method is None:row['failed'].append([g,k])
out=Path(__file__).with_name('small-scan.json')
out.write_text(json.dumps(results,indent=2)+'\n')
print(json.dumps({n:{'tested':x['tested'],'failed':len(x['failed']),'first':x['failed'][:3]} for n,x in results.items()}),flush=True)
