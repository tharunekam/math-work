"""Cross-check restricted witnesses and project every retained regular curve."""
from concurrent.futures import ProcessPoolExecutor
from collections import Counter
from pathlib import Path
from math import prod
import json,sys
from w10_follow import search

def check(task):
    row,power,budget=task;abc,_,xs=row;r=search(abc,10**power,budget)
    if r['status']=='completed':
        assert all(dict(r['marks']).get(x)==y for x,y in xs)
        assert all(prod(a*x+1 for a in abc)==y*y for x,y in r['marks'])
    return r
if __name__=='__main__':
    source,dest,power,budget=sys.argv[1:];z=sorted((json.loads(s) for s in Path(source).read_text().splitlines()),key=lambda row:(-len(row[2]),row[0][-1]));hist=Counter()
    with ProcessPoolExecutor(max_workers=2) as pool,Path(dest).open('w',buffering=1) as f:
        for r in pool.map(check,[(row,int(power),int(budget)) for row in z],chunksize=1):
            print(json.dumps(r,separators=(',',':')),file=f);hist[r['status'],len(r.get('marks',[]))]+=1
            if len(r.get('marks',[]))>=6:print('SIX',r,flush=True)
    print(dict(hist),flush=True)
