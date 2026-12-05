"""Search higher on curves whose first two-descent did not produce full rank coordinates."""
from pathlib import Path
import gzip,json,sys
from prescribed_rank import root,compute
from census_height import verified_model
from segments import rows

def main(shard,parts):
    models={tuple(v['abc']):[a for a,b in v['marks']] for v in map(json.loads,gzip.open(root.parent/'prescribed'/'wide-complete.jsonl.gz','rt'))}
    data=[]
    for f in root.glob('wide-ranks-*-of-*.jsonl'):
        for r in rows(f):
            if not r['uniform_bounds_passed']:data.append(r)
    data.sort(key=lambda r:r['abc']);dest=root/f'wide-recovery-{shard}-{parts}.jsonl';done={tuple(json.loads(s)['abc']) for s in dest.read_text().splitlines()} if dest.exists() else set()
    with dest.open('a',buffering=1) as o:
        for r in data:
            abc=tuple(r['abc']);idx=list(models).index(abc)
            if idx%parts!=shard or abc in done:continue
            attempts=[]
            if len(r.get('reduced',[]))!=r.get('upper'):
                for e in [4,8,16]:
                    try:
                        z=compute(abc,models[abc],e);attempts.append([e,z['lower'],z['upper'],len(z['reduced'])]);r=z
                    except Exception as exc:attempts.append([e,str(exc)[:160]])
                    if len(r.get('reduced',[]))==r.get('upper'):break
            ok=False
            if len(r.get('reduced',[]))==r.get('upper'):
                try:verified_model(r,7,10,150);ok=True
                except Exception as exc:attempts.append(['enlarged height test',type(exc).__name__])
            r.pop('height',None);r.update(uniform_bounds_passed=ok,extra_attempts=attempts);print(json.dumps(r,default=int,separators=(',',':')),file=o,flush=True)
if __name__=='__main__':main(*map(int,sys.argv[1:]))
