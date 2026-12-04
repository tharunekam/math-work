"""Exact all physically realizable seam signatures for each five-hole cap pattern."""
from seam33 import Solver,side_encoder,fp
from pathlib import Path
import json,time
def run(case):
    pats={tuple(sorted(map(tuple,json.loads(t)['holes']))) for t in Path('cap-five-patterns.jsonl').read_text().splitlines()};h=sorted(p for p in pats if p<=tuple(sorted((r,32-c) for r,c in p)))[case]
    cl,ts,hs,sg=side_encoder(True,5);cl.extend([[hs[z]] for z in h])
    keys=list(sg);back=json.loads(Path(f'cap-backbone-{case}.json').read_text()); yes={tuple(v) for v in back['required']};no={tuple(v) for v in back['impossible']};free=[k for k in keys if k not in yes|no]
    starts=time.monotonic();out=[];result='UNKNOWN'
    with Solver('cadical300',bootstrap_with=cl) as so:
        while time.monotonic()-starts<90 and len(out)<200000:
            if not so.solve():result='EXHAUSTED';break
            vs=set(so.get_model());decl=[sg[k] if sg[k] in vs else -sg[k] for k in free];so.add_clause([-x for x in decl])
            seam=tuple(i for i,k in enumerate(keys) if sg[k] in vs)
            out.append(seam)
    rec={'case':case,'status':result,'upper_holes':h,'key_order':keys,'free_indices':[keys.index(k) for k in free],'raw_profiles':out}
    Path(f'cap-seams-{case}.json').write_text(json.dumps(rec,separators=(',',':')))
    print('seams',case,result,len(free),len(out),round(time.monotonic()-starts,2),flush=True)
if __name__=='__main__':
    for i in range(6):run(i)
