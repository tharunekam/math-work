"""Project the new two-mark target models and check all previously retained inputs."""
from pathlib import Path
from math import isqrt,prod
import json
from local_fibers import search
root=Path(__file__).resolve().parent

def run():
    seeds={}
    for fn in ('five-projective-three-ten.jsonl','five-projective-three-eleventh-small.jsonl','fourmarks-projective-three.jsonl'):
        for row in map(json.loads,(root/fn).read_text().splitlines()):
            for target,points in row[-1]:
                if target!=row[0]:seeds.setdefault(tuple(target),set()).update(v for _,v in points)
    with (root/'projective-follow.jsonl').open('w') as out:
        for abc,points in seeds.items():
            r=search(abc,10**1000,40000)
            if r['status']=='completed':
                assert points<=set(dict(r['marks']))
                assert all(y*y==prod(1+t*x for t in abc) for x,y in r['marks'])
            print(abc,r['status'],len(r.get('marks',[])),flush=True)
            out.write(json.dumps(r,separators=(',',':'))+'\n');out.flush()
if __name__=='__main__':run()
