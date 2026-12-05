"""Project each audited square-anchor curve to a wider interval using the W10 verifier."""
import json
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from math import prod
from pathlib import Path
import sys
from w10_follow import search

def project(args):
    roots,known,power,streams=args
    coefficients=[r*r-1 for r in roots]
    row=search(coefficients,10**power,streams)
    if row['status']=='completed':
        assert [x for x,y in row['marks'] if x<=32768]==known
        assert all(prod(1+a*x for a in coefficients)==y*y for x,y in row['marks'])
    return row

def main():
    ledger,output,power,streams,count=sys.argv[1:]
    seeds=[]
    for line in Path(ledger).read_text().splitlines():
        if line.startswith('model '):
            r,s,t,n,*xs=map(int,line.split()[1:]);assert len(xs)==n
            seeds.append(((r,s,t),xs,int(power),int(streams)))
    with ProcessPoolExecutor(max_workers=2) as pool,Path(output).open('w',buffering=1) as out:
        stats=Counter()
        for row in pool.map(project,seeds[:int(count)],chunksize=2):
            print(json.dumps(row,separators=(',',':')),file=out,flush=True)
            stats[(row['status'],len(row.get('marks',[])))]+=1
            if len(row.get('marks',[]))>=6:print('SIX',row,flush=True)
    print(dict(stats))

if __name__=='__main__':main()
