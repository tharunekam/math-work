"""Prepare and inventory the exact order-12 to order-13 classification sources."""
import argparse
import gzip
import hashlib
import heapq
import json
import re
import shutil
import subprocess
import sys
from pathlib import Path


def git_blob(data):
    return hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()


def inventory(directory, target):
    modules={}
    for path in sorted(directory.glob("*.lean")):
        raw=path.read_bytes()
        imports=[]
        for line in raw.decode("utf-8").splitlines():
            found=re.match(r"^(?:public\s+)?import\s+(.+?)\s*$",line)
            if found:
                for module in found[1].split():
                    if module.startswith("FleetHelpers."):
                        imports.append(module.removeprefix("FleetHelpers."))
        modules[path.stem]=(git_blob(raw),tuple(sorted(set(imports))))
    reachable=set()
    stack=[target]
    while stack:
        name=stack.pop()
        if name in reachable:
            continue
        if name not in modules:
            raise ValueError(f"Missing source for {name}")
        reachable.add(name)
        stack.extend(modules[name][1])
    # The terminal-classification combinator is only needed for target 175.
    outside=set(modules)-reachable
    if outside-{"PairClassificationTerminal"}:
        raise ValueError(f"Unreachable sources: {sorted(outside)[:20]}")
    reverse={name:[] for name in reachable}
    unmet={name:len(modules[name][1]) for name in reachable}
    ready=[name for name in reachable if not unmet[name]]
    heapq.heapify(ready)
    for name in reachable:
        for dep in modules[name][1]:
            reverse[dep].append(name)
    result=[]
    while ready:
        name=heapq.heappop(ready)
        source,deps=modules[name]
        result.append(f"{name}\t{source}\t{','.join(deps)}\n")
        for dst in reverse[name]:
            unmet[dst]-=1
            if unmet[dst]==0:
                heapq.heappush(ready,dst)
    if len(result)!=len(reachable) or result[-1].split("\t",1)[0]!=target:
        raise ValueError("Incomplete dependency graph")
    return "".join(result).encode()


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("packet",type=Path)
    parser.add_argument("output",type=Path)
    parser.add_argument("goal",type=int,choices=(174,175))
    parser.add_argument("--expect-order",type=Path,help="compare with a previous complete gzipped index")
    args=parser.parse_args()
    packet=args.packet.resolve()
    out=args.output.resolve()
    folder=out/"FleetHelpers"
    if folder.exists() and any(folder.iterdir()):
        raise ValueError("Output must be fresh")
    folder.mkdir(parents=True,exist_ok=True)
    support=packet/"support"/"FleetHelpers"
    for source in sorted(support.glob("*.lean")):
        shutil.copyfile(source,folder/source.name)
    subprocess.run([sys.executable,str(packet/"materialize_classifications.py"),str(packet),
                    str(out),str(args.goal),"--complete","--bitmap"],check=True)
    target=f"ThirteenE{args.goal}Classification"
    order=inventory(folder,target)
    if args.expect_order and gzip.decompress(args.expect_order.read_bytes())!=order:
        raise ValueError("Prior source/dependency inventory changed")
    name=out/"dependency-order.tsv.gz"
    name.write_bytes(gzip.compress(order,compresslevel=9,mtime=0))
    result={"schema":"predecessor-source-inventory-v1","goal":args.goal,"Lean":"4.33.1",
        "target_namespace":"FleetHelpers."+target,"statement":"refute" if args.goal==175 else "classified",
        "input_manifest_git_blob":git_blob((packet/"index.json").read_bytes()),
        "required_parent_count":93 if args.goal==175 else 4974,
        "reachable_modules":order.count(b"\n"),"dependency_order_sha256":hashlib.sha256(order).hexdigest(),
        "compressed_git_blob":git_blob(name.read_bytes()),"compressed_bytes":name.stat().st_size}
    (out/"source-manifest.json").write_text(json.dumps(result,indent=2)+"\n")
    print(json.dumps(result,sort_keys=True),flush=True)


if __name__=="__main__":
    main()
