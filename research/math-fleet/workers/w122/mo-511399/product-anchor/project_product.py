"""Use the previous exact-factor solver on admissible large-w seeds."""
import json,sys
from concurrent.futures import ProcessPoolExecutor
from collections import Counter
from math import prod
from pathlib import Path
from w10_follow import search

def check(args):
    u,v,w,xs,power,budget=args
    abc=[u*v-1,u*w-1,v*w-1];row=search(abc,10**power,budget)
    if row['status']=='completed':
        assert [list(xy) for xy in row['marks'] if xy[0]<=96]==xs
        assert all(prod(a*x+1 for a in abc)==y*y for x,y in row['marks'])
    return row

if __name__=='__main__':
    seeds,out,low,high,power,budget=sys.argv[1:];models=sorted((json.loads(s) for s in Path(seeds).read_text().splitlines()),key=lambda r:r[2]); hist=Counter()
    jobs=[(*row,int(power),int(budget)) for row in models if int(low)<row[2]<=int(high)]
    with ProcessPoolExecutor(max_workers=2) as pool,Path(out).open('w',buffering=1) as f:
        for row in pool.map(check,jobs,chunksize=1):
            print(json.dumps(row,separators=(',',':')),file=f,flush=True);hist[row['status'],len(row.get('marks',[]))]+=1
            if len(row.get('marks',[]))>=6: print('SIX',row,flush=True)
    print(dict(hist),flush=True)
