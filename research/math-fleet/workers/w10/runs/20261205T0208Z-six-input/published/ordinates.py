"""Recover the positive marks of the reported five-input examples to 10^250."""
from pathlib import Path
from math import isqrt,prod
from concurrent.futures import ProcessPoolExecutor
import json,sys
here=Path(__file__).resolve().parent
pr=here.parent/'signature/prerequisites'
sys.path.insert(0,str(pr))
from follow import search
MODELS=[(1,55,276),(1,2,53),(1,5,26),(1,10,1407),(1,11,316075),(1,24,97),(1,84,10333),(5,24,3749),(1,571,27409),(1,8,28440881),(3,19,7858099),(1,119191,1183924204)]
def one(abc):
    r=search(abc,10**250,250000)
    if r['status']=='completed':
        assert len(r['marks'])>=5
        for x,y in r['marks']:assert y>0 and y*y==prod(1+a*x for a in abc)
    return r
if __name__=='__main__':
    with ProcessPoolExecutor(max_workers=3) as ex: out=list(ex.map(one,MODELS))
    for r in out:print(r['abc'],r['status'],[x for x,y in r.get('marks',[])],flush=True)
    (here/'table.json').write_text(json.dumps(out,indent=2)+'\n')
