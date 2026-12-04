from itertools import permutations
from math import lcm
from pathlib import Path
import json

results={}
for n in (8,9,10):
    d=lcm(*(a*a-b*b for a in range(1,n+1) for b in range(1,a)))
    weights={(a,b):d//(a*a-b*b) for a in range(1,n+1) for b in range(1,n+1) if a!=b}
    count=hits=0
    for interior in permutations(range(1,n-1)):
        path=(n-1,)+interior+(n,)
        count+=1
        hits+=sum(weights[a,b] for a,b in zip(path,path[1:]))==0
    results[n]={'D':d,'complete_paths':count,'solutions':hits}
    assert hits==0
Path(__file__).with_name('small-endpoints.json').write_text(json.dumps(results,indent=2)+'\n')
