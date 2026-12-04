"""Enumerate entire hole patterns (rather than tile tilings) in the five-hole end cap."""
import json,time
from pathlib import Path
from seam33 import side_encoder, Solver
def run(h,sec):
    assert h==5
    model,tiles,holes,sig=side_encoder(True,h);dest=Path('cap-five-patterns.jsonl'); end=time.monotonic()+sec
    with Solver('cadical300',bootstrap_with=model) as so:
        prior=set()
        if dest.exists():
            for line in dest.read_text().splitlines():
                zs=[tuple(z) for z in json.loads(line)['holes']]
                so.add_clause([-holes[z] for z in zs]);prior.add(tuple(sorted(zs)))
        n=0;status='UNKNOWN'
        while time.monotonic()<end:
            so.conf_budget(15000);sat=so.solve_limited()
            if sat is None:continue
            if not sat: status='EXHAUSTED';break
            vals={x for x in so.get_model() if x>0}
            zs=tuple(sorted(z for z,v in holes.items() if v in vals));assert len(zs)==5
            for q in set([zs,tuple(sorted((r,32-c) for r,c in zs))]):
                if q in prior:continue
                prior.add(q)
                so.add_clause([-holes[z] for z in q])
                with dest.open('a') as w:w.write(json.dumps({'holes':q},separators=(',',':'))+'\n')
            n+=1
            if n%100==0:print('models',n,'patterns',len(prior),flush=True)
        print(status,'patterns',len(prior),'models',n,so.accum_stats(),flush=True)
        Path('cap-five-status.json').write_text(json.dumps({'status':status,'patterns':len(prior),'stats':so.accum_stats()}))
if __name__=='__main__':run(5,100)
