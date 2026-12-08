"""Run selected signed-cycle schedules in increasing order of arithmetic cost."""
import argparse,hashlib,json
from pathlib import Path
from cycle_ratios import fixtures,orderings,run

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--seeds",required=True,type=Path);ap.add_argument("--campaign",required=True,type=Path)
    ap.add_argument("--engine",required=True,type=Path);ap.add_argument("--outdir",required=True,type=Path)
    ap.add_argument("--level",type=int,required=True,choices=(5,6,7));ap.add_argument("--tables",nargs="*",type=int)
    args=ap.parse_args()
    fixtures()
    doc=json.loads(args.campaign.read_bytes())
    assert doc["seeds_sha256"]==hashlib.sha256(args.seeds.read_bytes()).hexdigest()
    assert doc["orderings"]==[list(O) for O in orderings(6)]
    sha=hashlib.sha256(args.campaign.read_bytes()).hexdigest()
    args.outdir.mkdir(exist_ok=True,parents=True)
    tables=[(t["plans"][str(args.level)]["unsigned_ratios"],t) for t in doc["tables"] if not args.tables or t["table"] in args.tables]
    for cost,t in sorted(tables,key=lambda z:z[0]):
        j=t["table"]; dest=args.outdir/f"table-{j:02d}-k{args.level}.json"
        if dest.exists():
            old=json.loads(dest.read_bytes())
            if old.get("campaign_sha256")!=sha or old.get("coverage_level")!=args.level or old.get("table")!=j:
                raise ValueError(f"existing receipt is for a different plan: {dest}")
            continue
        idx=set(t["plans"][str(args.level)]["indices"])
        r=run(args.seeds,j,args.engine,(),idx)
        assert r["total_primitive_unsigned_ratios"]==cost
        r["coverage_level"]=args.level;r["campaign_sha256"]=sha
        tmp=dest.with_suffix(".tmp")
        tmp.write_text(json.dumps(r,indent=2)+"\n")
        tmp.replace(dest)
        rows=r["additional_rows"]
        five=[v for v in rows if len(v[-1])>=5]
        print(json.dumps({"table":j,"ratios":cost,"extra_four":len(rows)-len(five),"extra_five":five}),flush=True)
        if five:return

if __name__=="__main__":main()
