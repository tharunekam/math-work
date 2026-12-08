"""Exhaust all fifteen four-cycle classes on exact five-column rectangles."""
import argparse,json
from pathlib import Path
from cycle_ratios import fixtures,orderings,plan,run

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--seeds",nargs="+",type=Path,required=True)
    p.add_argument("--engine",type=Path,required=True);p.add_argument("--outdir",type=Path,required=True)
    args=p.parse_args();fixtures();jobs=[]
    for path in args.seeds:
        for i,(known,roots,_) in enumerate(json.loads(path.read_bytes()),1):
            assert len(roots)==5
            cost=sum(plan(roots,o)[3] for o in orderings(5))
            jobs.append((cost,path,i))
    args.outdir.mkdir(exist_ok=True,parents=True)
    for cost,path,i in sorted(jobs):
        dest=args.outdir/f"{path.stem}-{i}.json"
        if dest.exists():continue
        r=run(path,i,args.engine,())
        assert len(r["plans"])==15 and r["total_primitive_unsigned_ratios"]==cost
        tmp=dest.with_suffix('.tmp');tmp.write_text(json.dumps(r,indent=2)+"\n");tmp.replace(dest)
        new=[v for v in r["additional_rows"] if len(v[-1])>=5]
        print(path.stem,i,cost,len(r["additional_rows"]),new,flush=True)
        if new:return
if __name__=="__main__":main()
