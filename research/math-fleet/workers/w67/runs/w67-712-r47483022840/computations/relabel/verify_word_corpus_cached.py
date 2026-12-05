#!/usr/bin/env python3
"""Run the pinned positive-map Lean corpus on independent leaf shards, then join.

Inputs are the extracted source archive e1725c88bfa349b32fc213bf9266eb43f2d51542
and the complete foundational OLean archive a2d28cf392909342aab96880e2aac14e4df675a8.
A full join must supply exactly one independently generated artifact per scheduled
shard. A scoped join records its actual row/target coverage.
"""
import argparse
import hashlib
import io
import tarfile
import json
import os
import re
import shutil
import subprocess
import time
from pathlib import Path

MANIFEST = "beafd0d2ad96750d37354eb06989de15d994240334423ecd8393cca844417e93"
FOUNDATION = "8ffd9334079730d7b490d3a848ffb5b74bcfed23627710f125b6d45575a452ae"
LEAN_COMMIT = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
CORE = {"WordRelabel":"c8728f5e434124b7f9023c51f680fc6f5ed66502",
        "WordRelabelCorpus":"e1bff587d2cb6778cb12be121806e6a36736a174"}
AXIOMS = {"propext","Classical.choice","Quot.sound"}
TRUSTED_CACHES = {"8ae6c96128b2f13e1e0a60d095fbf42911f55debe4b351f77ba2c6f452acb912": "109c45ddc92272561a8bf1f969fe80678b879072"}

def require(ok,msg):
    if not ok:
        raise ValueError(msg)

def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def blob(p):
    b=p.read_bytes()
    return hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()

def load(p):
    return json.loads(p.read_bytes())

def save(p,value):
    tmp=p.with_suffix(".tmp")
    tmp.write_text(json.dumps(value,sort_keys=True,separators=(",",":"))+"\n")
    tmp.replace(p)

def initialized(args):
    version=subprocess.check_output(["lean","--version"],text=True).strip()
    require("version 4.33.1," in version and LEAN_COMMIT in version,"unrecognized Lean")
    require(digest(args.source/"manifest.json")==MANIFEST,"different source manifest")
    require(digest(args.foundation/"receipt.json")==FOUNDATION,"different foundation receipt")
    manifest=load(args.source/"manifest.json")
    records=load(args.foundation/"receipt.json")["records"]
    for n,r in records.items():
        require(r["exit"]==0 and digest(args.foundation/"FleetHelpers"/(n+".olean"))==r["olean_sha256"],n)
    require(not list((args.foundation/"FleetHelpers").glob("NativeMaps*.olean")),"unexpected corpus overlay in foundation")
    for n,h in CORE.items():
        require(blob(args.source/"FleetHelpers"/(n+".lean"))==h,n)
    for r in manifest["source_modules"]:
        require(digest(args.source/"FleetHelpers"/(r["name"]+".lean"))==r["sha256"],r["name"])
    allkeys={f"{s['n']}:{s['edges']}" for s in manifest["stages"]}
    keys=allkeys if args.targets=="all" else set(args.targets.split(","))
    require(keys and keys<=allkeys,"unknown target keys")
    stages=[s for s in manifest["stages"] if f"{s['n']}:{s['edges']}" in keys]
    prefixes={f"NativeMapsN{s['n']:02d}E{s['edges']:03d}" for s in stages}
    rows=[r for r in manifest["source_modules"] if any(r["name"].startswith(p) for p in prefixes)]
    leaves=[r for r in rows if r["imports"]==["WordRelabelCorpus"]]
    nonleaf=[r for r in rows if r["imports"]!=["WordRelabelCorpus"]]
    require(sum(r["rows"] for r in leaves)==sum(s["count"] for s in stages),"count mismatch")
    return version,stages,leaves,nonleaf,sorted(keys),len(keys)==len(allkeys)

def runner(args,version):
    out=args.out.resolve()
    require(not out.exists() or not any(out.iterdir()),"output must be a fresh directory")
    (out/"FleetHelpers").mkdir(parents=True,exist_ok=True)
    for n in load(args.foundation/"receipt.json")["records"]:
        (out/"FleetHelpers"/(n+".olean")).symlink_to((args.foundation/"FleetHelpers"/(n+".olean")).resolve())
    env={**os.environ,"LEAN_PATH":str(out)}
    traces={}
    def compile_(n):
        p=out/"FleetHelpers"/(n+".olean")
        cmd=["lean","-j1","-DElab.async=false","-DwarningAsError=true","--json","-o",str(p),"FleetHelpers/"+n+".lean"]
        start=time.monotonic()
        result=subprocess.run(cmd,cwd=args.source,env=env,capture_output=True,text=True)
        traces[n]={"source":blob(args.source/"FleetHelpers"/(n+".lean")),"command":cmd,"exit":result.returncode,
                   "stdout":result.stdout,"stderr":result.stderr,"wall_s":round(time.monotonic()-start,3)}
        if result.returncode==0:
            traces[n]["olean"]=digest(p)
        else:
            save(out/"failure.json",{"lean":version,"compile":traces})
            raise RuntimeError(n+" exited "+str(result.returncode))
    for n in CORE:
        compile_(n)
    return compile_,out,env,traces

def remove_foundation_links(out,foundation):
    for n in load(foundation/"receipt.json")["records"]:
        (out/"FleetHelpers"/(n+".olean")).unlink()

def checked_cache(paths,version,leaves):
    """Load only content-addressed prior corpus members selected for this run."""
    want={r["name"]:r for r in leaves}
    result={}
    for path in paths:
        sha=digest(path)
        require(sha in TRUSTED_CACHES and blob(path)==TRUSTED_CACHES[sha],"unrecognized reusable OLean packet")
        uncompressed=subprocess.check_output(["zstd","-q","-d","-c",str(path)])
        with tarfile.open(fileobj=io.BytesIO(uncompressed),mode="r:") as archive:
            manifest=json.load(archive.extractfile("manifest.json"))
            require(manifest["lean_version"]==version,"cached compiler mismatch")
            for n,r in manifest["sources"].items():
                if n not in want:
                    continue
                content=archive.extractfile("FleetHelpers/"+n+".olean").read()
                require(r["exit"]==0 and r["source_blob"]==want[n]["blob"] and r["source_sha256"]==want[n]["sha256"],n)
                require(hashlib.sha256(content).hexdigest()==r["olean_sha256"],"wrong cached OLean: "+n)
                entry={"mode":"exact_previous_kernel_receipt","cache_sha256":sha,"source":r["source_blob"],"exit":0,
                       "olean":r["olean_sha256"],"prior_command":r["command"],"prior_stdout":r["stdout_stderr"]}
                require(n not in result or result[n][0]["olean"]==entry["olean"],"inconsistent cache members")
                result[n]=(entry,content)
    return result

def membernames(leaves,index,shards):
    return [r["name"] for j,r in enumerate(leaves) if j%shards==index]

def verify_shards(args,common,leaves,cache):
    require(len(args.shard_dirs)==args.shards,"wrong number of input shards")
    found=set(); checked=[]
    for d in args.shard_dirs:
        packet=load(d/"receipt.json")
        require(all(packet.get(k)==v for k,v in common.items()),"shard has mismatched run conditions")
        i=packet["index"]
        require(0<=i<args.shards and i not in found and packet["mode"]=="leaf","repeated or invalid shard")
        found.add(i); expected=membernames(leaves,i,args.shards)
        require(packet["completed"]==expected and set(packet["compile"])==set(expected)|set(CORE),"shard membership mismatch")
        for n in [*CORE,*expected]:
            r=packet["compile"][n]
            p=d/"FleetHelpers"/(n+".olean")
            require(r["exit"]==0 and r["source"]==blob(args.source/"FleetHelpers"/(n+".lean")) and r["olean"]==digest(p),n)
            if r.get("mode")=="exact_previous_kernel_receipt":
                require(n in cache and r==cache[n][0],"missing or mismatched independent cached source receipt")
        checked.append((d,packet,expected))
    return checked

def execute(args):
    version,stages,leaves,nonleaf,targets,complete=initialized(args)
    common={"schema":"w67-map-kernel-v1","lean":version,"manifest":MANIFEST,"foundation":FOUNDATION,
            "targets":targets,"shards":args.shards}
    cache=checked_cache(args.known_cache,version,leaves)
    if args.mode=="join":
        packets=verify_shards(args,common,leaves,cache)
    cmd,out,env,records=runner(args,version)
    if args.mode=="leaf":
        require(0<=args.index<args.shards,"shard outside configured collection")
        owned=membernames(leaves,args.index,args.shards)
        for n in owned:
            if n in cache:
                records[n],content=cache[n]
                (out/"FleetHelpers"/(n+".olean")).write_bytes(content)
            else:
                cmd(n)
        remove_foundation_links(out,args.foundation)
        save(out/"receipt.json",{**common,"mode":"leaf","index":args.index,"completed":owned,"compile":records})
        return
    by_name={}
    for d,packet,expected in packets:
        for n in [*CORE,*expected]:
            r=packet["compile"][n]
            p=d/"FleetHelpers"/(n+".olean")
            if n in CORE:
                require(r["olean"]==records[n]["olean"],"different shared compiler output: "+n)
            else:
                destination=out/"FleetHelpers"/(n+".olean")
                try:
                    os.link(p,destination)
                except OSError:
                    shutil.copyfile(p,destination)
                by_name[n]=r["olean"]
    require(set(by_name)=={r["name"] for r in leaves},"union of immutable leaves incomplete")
    for r in nonleaf:
        cmd(r["name"])
    audits={}
    for s in stages:
        root=s["root"]; key=f"{s['n']}:{s['edges']}"
        if root is None:
            require(s["count"]==0,"positive stage missing root")
            audits[key]={"rows":0,"root":None};continue
        decl="FleetHelpers."+root+".checked"
        data="import FleetHelpers."+root+"\n#print axioms "+decl+"\n"
        probe=out/"Audit.lean";probe.write_text(data)
        argv=["lean","-j1","-DElab.async=false","-DwarningAsError=true",str(probe)]
        p=subprocess.run(argv,env=env,cwd=args.source,capture_output=True,text=True)
        lines=p.stdout.splitlines()
        require(p.returncode==0 and len(lines)==1 and not p.stderr,"stage root audit failed: "+root)
        m=re.fullmatch("'"+re.escape(decl)+"' depends on axioms: "+r"\[([^]]+)\]",lines[0])
        no=lines[0]=="'"+decl+"' does not depend on any axioms"
        require(no or (m and set(m[1].split(", "))<=AXIOMS),"unapproved axioms in "+root)
        audits[key]={"rows":s["count"],"root":root,"command":argv,"source":data,"stdout":p.stdout,"exit":p.returncode}
    rows=sum(s["count"] for s in stages)
    require(not complete or rows==65736,"wholly covered manifest has wrong row count")
    remove_foundation_links(out,args.foundation)
    save(out/"receipt.json",{**common,"mode":"join","complete_corpus":complete,"kernel_checked_rows":rows,
                              "leaf_hashes":by_name,"compile":records,"stage_audits":audits,
                              "shard_receipt_sha256":sorted(digest(d/"receipt.json") for d in args.shard_dirs)})
if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode",choices=["leaf","join"])
    parser.add_argument("--source",type=Path,required=True)
    parser.add_argument("--foundation",type=Path,required=True)
    parser.add_argument("--out",type=Path,required=True)
    parser.add_argument("--shards",type=int,required=True)
    parser.add_argument("--index",type=int,default=0)
    parser.add_argument("--known-cache",type=Path,action="append",default=[],help="optional allowlisted tar.zst; use the same on shard and join")
    parser.add_argument("--targets",default="all",help="all or e.g. 12:136,12:137")
    parser.add_argument("shard_dirs",type=Path,nargs="*")
    args=parser.parse_intermixed_args()
    require(0<args.shards<=256,"unsupported shard count")
    execute(args)
