"""Use the original rational group to test the remaining classes after re-centering."""
import json
from pathlib import Path
from integral_classes import kernel,mask
from cover_classes import known_classes
root=Path(__file__).resolve().parent
def run():
    records=[]
    for path in sorted(root.glob('reflected-family-*.json')):
        r=json.loads(path.read_text());t=r['t'];b=12*t+7;c=12*t*t+19*t+8
        sr=next(z for z in map(json.loads,(root/'seed-ranks.jsonl').read_text().splitlines()) if z['t']==t)
        S,sel=kernel(sr);n=len(S)
        point=next(json.loads(f.read_text()) for f in root.glob('fiber-*-*-*.json') if json.loads(f.read_text()).get('t')==t)
        group=known_classes(sr['roots'],S,point['points'])
        pending=[];eliminated=[]
        for d in r['unresolved']:
            m=mask((1+c*t)*d[2]*b,S)+(mask((1+b*t)*d[1]*c,S)<<n)
            if len(group)==2**(point['upper']+2) and m not in group:eliminated.append(d)
            else:pending.append(d)
        records.append(dict(t=t,exact=(not pending),positive_inputs=r['confirmed'],rank_bound=point['upper'],known_group_class_count=len(group),eliminated_by_global_group=eliminated,pending=pending))
    (root/'reflected-global-groups.json').write_text(json.dumps(records,indent=2)+'\n')
    print([(r['t'],r['exact']) for r in records])
if __name__=='__main__':run()
