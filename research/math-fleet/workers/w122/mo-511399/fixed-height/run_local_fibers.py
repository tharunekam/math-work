from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
from math import isqrt,prod
from collections import Counter
import json,sys
from local_fibers import search

def run(job):
    abc,limit,budget=job;row=search(abc,limit,budget)
    if limit<=1000:
        direct=[]
        for x in range(1,limit+1):
            v=prod(1+j*x for j in abc);y=isqrt(v)
            if y*y==v:direct.append((x,y))
        assert row['status']=='completed' and row['marks']==direct,(abc,direct,row)
    return row
if __name__=='__main__':
    import itertools
    source,out,limit,budget=sys.argv[1:];limit=int(limit);budget=int(budget)
    models=list(itertools.combinations(range(1,15),3)) if source=='control' else [json.loads(s)[0] for s in Path(source).read_text().splitlines()];counts=Counter()
    with ProcessPoolExecutor(max_workers=2) as pool,Path(out).open('w',buffering=1) as fp:
        for row in pool.map(run,((abc,limit,budget) for abc in models)):
            print(json.dumps(row,separators=(',',':')),file=fp);counts[row['status'],len(row.get('marks',[]))]+=1
            if len(row.get('marks',[]))>=6:print('SIX',row,flush=True)
    print(counts,flush=True)
