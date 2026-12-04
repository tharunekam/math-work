"""Check frozen cover independently of the scheduler and replay its direct original-clause RUP subset."""
import hashlib,json,sys
from audit import HERE,HIT,read_formula,validate_split
here=HERE/sys.argv[1]
manifest=json.loads((here/'SHA256.json').read_text())
for name,want in manifest.items():assert hashlib.sha256((here/name).read_bytes()).hexdigest()==want
info=json.loads((here/'report.json').read_text());root=tuple(info['outer_assumptions'])
cell=info['tail_first_red_DIMACS'];assert root==tuple(-v for v in range(262,cell))+(cell,)
pos,neg=read_formula();pending={root};closed=[]
for event in json.loads((here/'partition-events.json').read_text()):
    src=tuple(event['cube']);pending.remove(src)
    if event['status']=='UNSAT':closed.append((src,event['log'],'external-UNSAT-status'))
    else:
        assert event['status']=='UNKNOWN';earlier,later=validate_split(src,event['frames'],pos,neg)
        closed.extend((c,event['log'],'external-prior-sibling-status') for c in earlier)
        assert not pending.intersection(later);pending.update(later)
wanted=json.loads((here/'obligations.json').read_text())
assert [(tuple(r['cube']),r['source_log'],r['evidence']) for r in wanted]==closed
assert pending==set(map(tuple,json.loads((here/'pending.json').read_text())))
base=HIT.parent.parent/'certificate/h4.cnf'
assert hashlib.sha256(base.read_bytes()).hexdigest()=='0a9cd64aebf3f41ebac7ea461be333b9904ce6e94e133e7e526144273d3cd729'
cnf=[tuple(map(int,l.split()[:-1])) for l in base.read_text().splitlines()[1:]]
rup=0;cubes={r[0] for r in closed}
for line in (here/'original-unit-clauses.lrat').read_text().splitlines():
    step,*w=map(int,line.split());assert step==len(cnf)+rup+1
    cut=w.index(0);cube=tuple(-v for v in w[:cut]);assert cube in cubes and w[-1]==0
    vals=set(cube);used=w[cut+1:-1];assert used
    for i,h in enumerate(used):
        row=cnf[h-1];assert 1<=h<=len(cnf) and not vals.intersection(row)
        live=[x for x in row if -x not in vals]
        if i==len(used)-1:assert not live
        else:assert len(live)==1;vals.add(live[0])
    rup+=1
print({'verified_exhaustive_partition':True,'external_obligations':len(closed),'open':len(pending),'original_RUP_discharged':rup,'full_refutation':False})
