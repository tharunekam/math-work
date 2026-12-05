"""Construct a trimmed proof for H1 with prescribed inner signs."""
from pathlib import Path
from collections import defaultdict
import json,sys
Q=Path(__file__).resolve().parent
sys.path.insert(0,str(Q.parent))
from central_search import SPLIT,formula
from geometric_cnf import instance
from core_minimize import search,evaluate
def data(key):
    units,v,_,_=formula(SPLIT,1)
    p=((4,6,8),(7,9,11))
    return units+tuple((*t,s=='T') for t,s in zip(p,key)),*instance(units+tuple((*t,s=='T') for t,s in zip(p,key)))
def main(key):
    u,v,r=data(key)
    best=None
    core=list(range(1,len(r)+1))
    for seed in [0,0,3,6,9,12,15]:
        res=search(r,len(v),core,seed,40)
        if not res: continue
        core,steps,_=res
        stats=evaluate(core,steps)
        print(key,seed,stats,flush=True)
        size=stats['score']
        if best is None or size<best:
            best=size
            (Q/(key+'.json')).write_text(json.dumps(dict(seed=seed,score=stats,units=u,core=core,steps=steps),separators=(',',':')))
if __name__=='__main__':main(sys.argv[1])
