"""Choose a rigorously covering minimum-cost cycle schedule on each five-column grid."""
import argparse,hashlib,json
from itertools import combinations
from pathlib import Path
from cycle_ratios import fixtures,orderings,plan,run
from split_support import cval

def schedules(limit):
    orders=list(orderings(5));eligible=set()
    for extra in combinations(range(1,16),limit-1):
        S=(0,)+extra;v=0
        for i,(a,b,c,d) in enumerate(orders):
            if len({(cval(s,(a,d)),cval(s,(b,c))) for s in S})<4:v|=1<<i
        assert v
        eligible.add(v)
    constraints=[]
    for elig in sorted(eligible,key=int.bit_count):
        if not any((c&elig)==c for c in constraints):constraints.append(elig)
    covers=[]
    for m in range(1,1<<15):
        if all(m&e for e in constraints) and not any((c&m)==c for c in covers):
            covers.append(m)
    return covers,len(eligible),len(constraints)
def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--seeds',type=Path,nargs='+',required=True)
    p.add_argument('--out',type=Path,required=True);p.add_argument('--level',type=int,choices=range(1,9),required=True)
    p.add_argument('--engine',type=Path,required=True);p.add_argument('--tables',type=int,nargs='*')
    a=p.parse_args();fixtures();sch,ne,nc=schedules(a.level);ords=list(orderings(5));jobs=[]
    for src in a.seeds:
        data=json.loads(src.read_bytes())
        for i,(old,roots,meta) in enumerate(data,1):
            if a.tables and i not in a.tables:continue
            cost=[plan(roots,o)[-1] for o in ords]
            scored=[(sum(c for j,c in enumerate(cost) if m>>j&1),m) for m in sch]
            w,best=min(scored)
            jobs.append((w,src,i,best))
    a.out.mkdir(exist_ok=True,parents=True)
    for cost,src,i,mask in sorted(jobs):
        dst=a.out/f'{src.stem}-{i:03d}-k{a.level}.json'
        sha=hashlib.sha256(src.read_bytes()).hexdigest()
        if dst.exists():
            rr=json.loads(dst.read_bytes())
            assert rr["seeds_sha256"]==sha and rr["support_limit"]==a.level and rr["table"]==i and rr["schedule_mask"]==mask
            continue
        r=run(src,i,a.engine,(),{j for j in range(15) if mask>>j&1})
        assert r['total_primitive_unsigned_ratios']==cost
        r.update(support_limit=a.level,schedule_mask=mask,distinct_eligible_masks=ne,minimal_constraints=nc,minimal_schedules=len(sch))
        tmp=dst.with_suffix('.tmp');tmp.write_text(json.dumps(r,separators=(',',':'))+'\n');tmp.replace(dst)
        five=[v for v in r['additional_rows'] if len(v[-1])>=5]
        if five:print(src.name,i,five,flush=True);return
        print(i,cost,len(r['additional_rows']),flush=True)
if __name__=="__main__":main()
