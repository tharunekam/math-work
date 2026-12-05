"""Export the geometric cube and chosen branch literals for every terminal world."""
import argparse
from pathlib import Path
import hashlib
import json

p=argparse.ArgumentParser(description=__doc__)
for name in ['seeds','trees','cores','out']:p.add_argument(name,type=Path)
a=p.parse_args();a.out.mkdir(exist_ok=True)
worlds=[];pool=set();decisions=0
def walk(it,assigned,pair):
    global decisions
    lit=next(it)
    if not lit:
        worlds.append(str(pair)+' '+' '.join(map(str,assigned)))
        return
    decisions+=1
    walk(it,[*assigned,lit],pair)
    walk(it,[*assigned,-lit],pair)

for i,(seed,tree,rows) in enumerate(zip(a.seeds.read_text().splitlines(),a.trees.read_text().splitlines(),a.cores.read_text().splitlines(),strict=True)):
    given=seed.split();plan=tree.split();assert given[:2]==plan[:2]
    terms=iter(map(int,plan[4:]));walk(terms,list(map(int,given[2:])),i)
    assert next(terms,None) is None
    pool.update(map(int,rows.split()))
assert i+1==1899 and len(worlds)==17329 and decisions==15430 and len(pool)==13211
(a.out/'worlds.txt').write_text('\n'.join(worlds)+'\n')
(a.out/'pool.txt').write_text(' '.join(map(str,sorted(pool)))+'\n')
(a.out/'source.json').write_text(json.dumps({'pairs':i+1,'worlds':len(worlds),'decisions':decisions,'initial_pool':len(pool),'sha256':{k.name:hashlib.sha256(k.read_bytes()).hexdigest() for k in [a.seeds,a.trees,a.cores,a.out/'worlds.txt',a.out/'pool.txt']}},indent=2)+'\n')
