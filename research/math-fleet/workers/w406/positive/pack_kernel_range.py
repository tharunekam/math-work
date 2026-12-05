"""Pack one contiguous set of accepted kernel commands, source files and exact output."""
import argparse
import gzip
import io
import json
from pathlib import Path
import tarfile
from kernel_inventory import checked_names, digest

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("results",type=Path)
    parser.add_argument("modules",type=Path)
    parser.add_argument("first",type=int)
    parser.add_argument("last",type=int)
    parser.add_argument("output",type=Path)
    args=parser.parse_args()
    if not 0 <= args.first <= args.last < 3973:
        parser.error("invalid inclusive W114 catalogue range")
    by_start={}
    for f in args.results.glob("rows_*.json"):
        info=json.loads(f.read_text())
        first,last=info["first_row"],info["last_row"]
        if info["exit_status"] or not args.first <= first <= last <= args.last:
            continue
        old=by_start.get(first)
        if old is None or old[0]<last:
            by_start[first]=(last,f,info)
    files={"results/inputs.json":(args.results/"inputs.json").read_bytes(),
           "lowmem/compact-build.json":(args.modules/"compact-build.json").read_bytes()}
    pos=args.first
    while pos <= args.last:
        if pos not in by_start:
            raise ValueError(f"missing accepted kernel command beginning at row {pos}")
        end,f,info=by_start[pos]
        src=f.with_suffix(".lean")
        log=f.with_suffix(".log")
        raw=src.read_bytes()
        stdout=log.read_bytes()
        if (digest(raw)!=info["source_sha256"] or digest(stdout)!=info["stdout_sha256"] or
                not checked_names([(i,"") for i in range(pos,end+1)],stdout.decode())):
            raise ValueError(f"invalid source or axiom output at {f}")
        for saved,blob in [(f,f.read_bytes()),(src,raw),(log,stdout)]:
            files["results/"+saved.name]=blob
        pos=end+1
    receipt={"first":args.first,"last":args.last,"accepted_contiguous":args.last-args.first+1,
             "mode":"Independent combined by decide +kernel declarations with empty axiom lists",
             "sha256":{n:digest(raw) for n,raw in files.items()}}
    files["receipt.json"]=(json.dumps(receipt,indent=2)+"\n").encode()
    args.output.parent.mkdir(parents=True,exist_ok=True)
    with args.output.open("wb") as target, gzip.GzipFile(fileobj=target,mode="wb",mtime=0) as z:
        with tarfile.open(fileobj=z,mode="w|") as bundle:
            for name,raw in sorted(files.items()):
                member=tarfile.TarInfo(name)
                member.size=len(raw)
                member.mode=0o644
                bundle.addfile(member,io.BytesIO(raw))
    print(f"{args.first}..{args.last} {digest(args.output.read_bytes())} {args.output.stat().st_size}")
if __name__=="__main__":
    main()
