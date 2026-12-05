"""Follow each model retained by the input sieve through the given Pell ceiling."""
import argparse
from concurrent.futures import ProcessPoolExecutor
from hashlib import sha256
from math import prod
from pathlib import Path
import json, sys
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'signature/prerequisites'))
from follow import search

def project(task):
    b,c,small,bound,xmax=task
    abc=[1,b,c]
    row=search(abc,bound,1000000)
    if row['status']=='completed':
        assert [x for x,y in row['marks'] if x<=xmax]==small
        assert all(prod(1+a*x for a in abc)==y*y for x,y in row['marks'])
    return row

def main():
    p=argparse.ArgumentParser();p.add_argument('census',type=Path);p.add_argument('output',type=Path)
    p.add_argument('power',type=int);p.add_argument('xmax',type=int)
    p.add_argument('--least',type=int,default=3);p.add_argument('--workers',type=int,default=4)
    t=p.parse_args()
    rows=[]
    for line in t.census.read_text().splitlines():
        if not line.startswith('M '):continue
        b,c,*m=map(int,line.split()[1:])
        if len(m)>=t.least:rows.append((b,c,m,10**t.power,t.xmax))
    rows.sort(key=lambda r:(-len(r[2]),r[0],r[1]))
    with ProcessPoolExecutor(max_workers=t.workers) as pool,t.output.open('w',buffering=1) as out:
        for row in pool.map(project,rows,chunksize=1):
            out.write(json.dumps(row,separators=(',',':'))+'\n')
            if len(row.get('marks',[]))>=6:print('SIX',row,flush=True)
    print(len(rows),sha256(t.output.read_bytes()).hexdigest())

if __name__=='__main__':main()
