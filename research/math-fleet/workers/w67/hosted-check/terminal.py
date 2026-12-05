"""Compile one disjoint part of the order-14 obstruction, or verify their joint conclusion."""
import argparse
import csv
import gzip
import hashlib
import io
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tarfile
import time


def check(condition, message):
    if not condition:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def blob(data):
    return hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()


def read_plan(packet):
    source=gzip.decompress((packet/"dependency-order.tsv.gz").read_bytes())
    check(digest(source)=="108bad3f50a86535fccc4a84d450bdabeb6958601ebc6d08dff6802b71d4a74e","Unexpected source closure")
    return list(csv.DictReader(io.StringIO(source.decode()),delimiter="\t"))


def distribute(rows,shard_count):
    groups={i:[] for i in range(138)}
    other=[]
    for row in rows:
        m=re.fullmatch(r"FourteenCase(\d{3})(Data|Leaf\d+|CoreShape)?",row["module"])
        if m:
            groups[int(m[1])].append(row["module"])
        elif row["origin"]=="generated":
            other.append(row["module"])
    check(len(other)==19 and other[-1]=="Fourteen174Frontier","Invalid final cohort")
    bins=[[] for _ in range(shard_count)]
    loads=[0]*shard_count
    for i in sorted(groups,key=lambda k:(-len(groups[k]),k)):
        check(f"FourteenCase{i:03d}CoreShape" in groups[i],"Missing case shape")
        j=min(range(shard_count),key=lambda s:(loads[s],s))
        bins[j].append(i)
        loads[j]+=len(groups[i])
    return groups,bins,other


def restore_oleans(archive,expected,build):
    seen=set()
    proc=subprocess.Popen(["zstd","-qdc",str(archive)],stdout=subprocess.PIPE)
    with proc.stdout, tarfile.open(fileobj=proc.stdout,mode="r|") as tar:
        for item in tar:
            if not item.isfile() or not item.name.endswith(".olean"):
                continue
            name=Path(item.name).stem
            check(item.name==f"FleetHelpers/{name}.olean" and name in expected and name not in seen,
                  "Unexpected compiled module "+item.name)
            data=tar.extractfile(item).read()
            check(digest(data)==expected[name],"Compiled module mismatch "+name)
            (build/item.name).write_bytes(data)
            seen.add(name)
    check(proc.wait()==0 and seen==set(expected),"Incomplete compiled archive")


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("packet",type=Path)
    p.add_argument("request",type=Path)
    p.add_argument("mode",choices=["shard","final","plan"])
    p.add_argument("--shard",type=int,default=-1)
    p.add_argument("--inputs",type=Path)
    a=p.parse_args()
    packet=a.packet.resolve()
    req=json.loads(a.request.read_text())
    rows=read_plan(packet)
    groups,bins,cohort=distribute(rows,req["shards"])
    if a.mode=="plan":
        print(json.dumps({"case_count":sum(map(len,bins)),"shard_modules":[sum(len(groups[i]) for i in b) for b in bins],
                          "cohort":cohort,"total_modules":len(rows)}))
        return
    out=Path("results").resolve();out.mkdir(exist_ok=True)
    generated=Path("generated").resolve()
    build=Path("build").resolve();(build/"FleetHelpers").mkdir(parents=True,exist_ok=True)
    os.environ["LEAN_PATH"]=str(build)
    records=out/"commands.jsonl"
    def run(label,args,cwd,expected=0):
        start=time.monotonic()
        r=subprocess.run(list(map(str,args)),cwd=cwd,capture_output=True,text=True)
        item={"label":label,"cwd":str(cwd),"argv":list(map(str,args)),"exit":r.returncode,"seconds":round(time.monotonic()-start,3),
              "stdout":r.stdout,"stderr":r.stderr}
        with records.open("a") as f:f.write(json.dumps(item,separators=(",",":"))+"\n")
        if expected is not None:
            check(r.returncode==expected,label+" failed: "+(r.stdout+r.stderr)[-3000:])
        return r
    version=run("compiler",["lean","--version"],Path.cwd()).stdout.strip()
    check(req["lean_commit"] in version,"Compiler commit mismatch")
    run("materialize",[sys.executable,packet/"prepare_terminal_packet.py",packet,generated],Path.cwd())
    check((generated/"dependency-order.tsv").read_bytes()==gzip.decompress((packet/"dependency-order.tsv.gz").read_bytes()),
          "Generated source order differs")
    source_by={r["module"]:r for r in rows}
    capsule=packet/"pilot-olean-capsule.tar.zst"
    check(digest(capsule.read_bytes())=="5a020b41b55647a23395b5108e568e064b7bfe50d26f56b8bc5a253a0e0aee6c","Pilot archive mismatch")
    pilot=json.loads((packet/"receipts/pilot.json").read_text())["sources"]
    check(len(pilot)==42 and all(source_by[k]["git_blob"]==v["source_git_oid"] for k,v in pilot.items()),"Source mismatch in compiled pilot")
    restore_oleans(capsule,{k:v["olean_sha256"] for k,v in pilot.items()},build)
    present=set(pilot)
    own={}
    missing={}
    if a.mode=="shard":
        check(0<=a.shard<len(bins),"Invalid shard")
        cases=sorted(bins[a.shard])
        required={name for i in cases for name in groups[i]}
    else:
        check(a.inputs is not None,"Need input artifacts to close the proof")
        cases=list(range(138))
        for i,expected_cases in enumerate(bins):
            folder=a.inputs/f"terminal-part-{i}"
            part=json.loads((folder/"manifest.json").read_text())
            check(part["complete"] and part["packet"]==req["packet_tree"] and part["compiler"]==version and part["cases"]==sorted(expected_cases),"Shard metadata mismatch")
            e={name for k in expected_cases for name in groups[k]}
            check(set(part["oleans"])==e and not (e & present),"Shard source coverage mismatch")
            archive=folder/"oleans.tar.zst"
            check(digest(archive.read_bytes())==part["archive_sha256"],"Shard package hash mismatch")
            restore_oleans(archive,part["oleans"],build)
            present.update(e)
        required=set(cohort)
    for row in rows:
        name=row["module"]
        if name in present or name not in required and name!="CoreDegreeCohort":continue
        origin=packet if row["origin"]=="packet" else generated
        source=origin/row["relative_path"]
        check(blob(source.read_bytes())==row["git_blob"],"Incorrect source "+name)
        deps=set(filter(None,row["prerequisites"].split(",")))
        if not deps<=present:
            missing[name]="unavailable dependencies: "+",".join(sorted(deps-present))
            continue
        output=build/"FleetHelpers"/(name+".olean")
        flags=["lean","-j1","-DElab.async=false","-DwarningAsError=true","--json","-o",output,row["relative_path"]]
        result=run(name,flags,origin,expected=None)
        if result.returncode:
            missing[name]=f"compiler exit {result.returncode}"
            print(name,missing[name],(result.stdout+result.stderr)[-500:],flush=True)
            continue
        present.add(name)
        if name in required:own[name]=digest(output.read_bytes())
    check(set(own).isdisjoint(missing),"Invalid state")
    audit_names=([f"FourteenCase{i:03d}" for i in cases if f"FourteenCase{i:03d}CoreShape" in own]
                 if a.mode=="shard" else (["Fourteen174Frontier"] if "Fourteen174Frontier" in own else []))
    declarations=["FleetHelpers."+m+(".actual_core_case" if a.mode=="shard" else ".refute") for m in audit_names]
    commands=[("import FleetHelpers."+m+("CoreShape" if a.mode=="shard" else "")) for m in audit_names]
    audit=out/"TerminalAudit.lean"
    audit.write_text("\n".join(commands+["#print axioms "+d for d in declarations])+"\n")
    footprints={}
    if declarations:
        result=run("audit",["lean","-j1","-DElab.async=false","-DwarningAsError=true","--json",audit.name],out)
        messages=[json.loads(s) for s in result.stdout.splitlines() if s.strip()]
        for i,d in enumerate(declarations,len(commands)+1):
            hit=[m["data"].strip() for m in messages if m.get("severity")=="information" and m.get("pos",{}).get("line")==i]
            check(len(hit)==1,"Missing axiom report "+d)
            if hit[0]==f"'{d}' does not depend on any axioms": axioms=[]
            else:
                match=re.fullmatch("'"+re.escape(d)+r"' depends on axioms: \[([^\]]*)\]",hit[0])
                check(match is not None,"Unrecognized axiom report "+d)
                axioms=[s.strip() for s in match[1].split(",") if s.strip()]
            check(set(axioms)<={"propext","Classical.choice","Quot.sound"},"Unexpected axiom "+d)
            footprints[d]=axioms
    archive=out/"oleans.tar.zst"
    contents="".join("FleetHelpers/"+n+".olean\n" for n in sorted(own))
    subprocess.run(["tar","--sort=name","--mtime=@0","--owner=0","--group=0","--numeric-owner","--zstd","-cf",str(archive),"-T","-"],
                   input=contents,cwd=build,text=True,check=True)
    complete=(set(own)==required and not missing and len(footprints)==(len(cases) if a.mode=="shard" else 1))
    result={"packet":req["packet_tree"],"compiler":version,"worker_commit":Path("worker-commit.txt").read_text().strip(),
            "mode":a.mode,"cases":cases,"oleans":own,"archive_sha256":digest(archive.read_bytes()),
            "missing":missing,"footprints":footprints,"complete":complete}
    (out/"manifest.json").write_text(json.dumps(result,indent=2,sort_keys=True)+"\n")
    check(complete,f"Unfinished modules: {len(required-set(own))}, total failed/blocked: {len(missing)}")


if __name__=="__main__":
    main()
