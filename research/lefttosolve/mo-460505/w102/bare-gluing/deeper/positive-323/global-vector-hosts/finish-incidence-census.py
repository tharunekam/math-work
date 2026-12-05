"""Assemble all lossless hosted and local range receipts. Refuse missing or overlapping ranges."""
import argparse
import base64
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys
import zlib

def assemble(directory):
    progress=[]
    aggregate=bytearray(597872)
    metrics={key:0 for key in ("visited","disjoint","consistent_prescriptions","supports","templates")}
    for path in sorted(directory.glob("r*.json")):
        m=re.fullmatch(r"r(\d{6})-(\d{6})\.json",path.name)
        if not m:
            raise ValueError(f"invalid range filename {path.name}")
        begin,end=map(int,m.groups())
        record=json.loads(path.read_bytes())
        stats=record["stats"]
        assert (begin,end)==(stats["begin"],stats["end"]) and 0<=begin<end<=925771
        assert stats["visited"]==end-begin and record["raw_bytes"]==len(aggregate)
        assert record["engine_commit"]=="8b4617259dcd6057a8f8661248580bf458355e87"
        assert record["input_signed_mask_sha256"]=="233fef2dcfd2c63c433b2076ea4918046c60863fe714756c42f0507f85f89b51"
        assert record["incidence_labels_sha256"]=="af04632b58ff3bc9ce6e3101ae1f445db1650ce525e68c55a691f0c1f53760dc"
        data=zlib.decompress(base64.b64decode(record["bitmask_zlib_base64"],validate=True))
        assert len(data)==len(aggregate) and sha256(data).hexdigest()==record["bitmask_sha256"]
        assert sum(b.bit_count() for b in data)==stats["possible_cells"]
        aggregate=bytearray(a|b for a,b in zip(aggregate,data))
        progress.append((begin,end))
        for key in metrics: metrics[key]+=stats[key]
    missing=[]
    current=0
    for begin,end in sorted(progress):
        if begin<current:
            raise ValueError(f"overlap at {begin}, previous end {current}")
        if begin>current: missing.append((current,begin))
        current=end
    if current<925771: missing.append((current,925771))
    return aggregate,metrics,missing

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("ranges",type=Path)
    parser.add_argument("inputs",type=Path,help="Output directory from export-inputs.mjs")
    parser.add_argument("--inspect",action="store_true")
    args=parser.parse_args()
    aggregate,metrics,missing=assemble(args.ranges)
    print(json.dumps({"metrics":metrics,"missing":missing}))
    if args.inspect: return
    if missing: raise SystemExit("Complete the missing ranges before deducing unsupported signed orbits.")
    args.inputs.mkdir(parents=True,exist_ok=True)
    (args.inputs/"all-incidence.bin").write_bytes(aggregate)
    subprocess.run([sys.executable,str(Path(__file__).with_name("summarize.py")),str(args.inputs),
                    str(args.inputs/"native-possible.bin"),"all-incidence"],check=True)
    before=json.loads(Path(__file__).with_name("all-hosts-forbidden-sums.json").read_bytes())
    old=zlib.decompress(base64.b64decode(before["bitmask_zlib_base64"],validate=True))
    assert sha256(old).hexdigest()==before["bitmask_sha256"]
    new=(args.inputs/"delta.bin").read_bytes()
    assert all((a&~b)==0 for a,b in zip(old,new))
    increment=bytes(b&~a for a,b in zip(old,new))
    full=(args.inputs/"union.bin").read_bytes()
    result={"baseline_archive":"e54abc6ee8111c49efff0a819bc66a269c3e0595","initial_signed_cells":616498,
            "range_statistics":metrics,"new_signed_cells":sum(b.bit_count()for b in increment),
            "total_signed_cells":sum(b.bit_count()for b in full),
            "possible_non_native_sha256":sha256(aggregate).hexdigest(),"union_sha256":sha256(full).hexdigest(),
            "bitmask_sha256":sha256(increment).hexdigest(),"bitmask_zlib_base64":base64.b64encode(zlib.compress(increment,9)).decode(),
            "scope":"Only the rooted 323 elementary abelian translation subcase."}
    assert result["new_signed_cells"]%3==0 and result["total_signed_cells"]==616498+result["new_signed_cells"]
    (args.inputs/"incidence-hosts-forbidden-sums.json").write_text(json.dumps(result,sort_keys=True,separators=(",",":"))+"\n")
    print(json.dumps({k:v for k,v in result.items() if k!="bitmask_zlib_base64"}))

if __name__=="__main__":
    main()
