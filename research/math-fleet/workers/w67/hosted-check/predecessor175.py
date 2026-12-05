"""Compile the exact 93 order-12 exclusions and audit the joined order-13 theorem."""
import argparse
import gzip
import hashlib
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



def plan(packet, request):
    raw=gzip.decompress((packet/"dependency-order.tsv.gz").read_bytes())
    check(digest(raw)==request["dependency_order_sha256"],"Unexpected source inventory")
    rows={}
    for line in raw.decode().splitlines():
        name,oid,imports=line.split("\t")
        deps=tuple(filter(None,imports.split(",")))
        check(re.fullmatch(r"[A-Za-z][A-Za-z0-9]*",name) and re.fullmatch(r"[a-f0-9]{40}",oid),
              "Invalid source name or digest")
        check(name not in rows and set(deps)<=rows.keys(),"Duplicate or unordered dependency: "+name)
        rows[name]=(oid,deps)
    head="ThirteenE175Classification"
    check(len(rows)==2118 and list(rows)[-1]==head and request["target"]=="FleetHelpers."+head+".refute",
          "Unexpected predecessor graph")
    parents={j:set() for j in range(4881,4974)}
    base=set()
    cohort=set()
    for name in rows:
        m=re.fullmatch(r"ThirteenE175P(\d{4})(?:Data|Leaf\d+|Shape)?",name)
        if m:
            check(int(m[1]) in parents,"Invalid parent index")
            parents[int(m[1])].add(name)
        elif name.startswith(head):
            cohort.add(name)
        else:
            base.add(name)
    check(len(base)==39 and len(cohort)==7,"Incomplete shared stage")
    bins=[[] for _ in range(request["shards"])]
    loads=[0]*len(bins)
    for j in sorted(parents,key=lambda i:(-len(parents[i]),i)):
        group=parents[j]
        stem=f"ThirteenE175P{j:04d}"
        check({stem,stem+"Data",stem+"Shape"}<=group and
              all(set(rows[x][1])<=base|group for x in group),"Incomplete or coupled parent")
        place=min(range(len(bins)),key=lambda i:(loads[i],i))
        loads[place]+=len(group);bins[place].append(j)
    return rows,base,cohort,parents,[sorted(b) for b in bins],loads


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("packet",type=Path)
    p.add_argument("request",type=Path)
    p.add_argument("mode",choices=["plan","foundation","part","cohort"])
    p.add_argument("--shard",type=int)
    p.add_argument("--inputs",type=Path,default=Path("parts"))
    a=p.parse_args()
    packet=a.packet.resolve()
    req=json.loads(a.request.read_bytes())
    check(req["schema"]=="w67-predecessor-175-kernel-v1" and req["goal"]==175
          and 1<=req["shards"]<=32,"Unknown request")
    rows,base,cohort,parents,bins,loads=plan(packet,req)
    if a.mode=="plan":
        print(json.dumps({"modules":len(rows),"support":len(base),"cohort":len(cohort),
                          "parent_ids":bins,"parent_modules":loads}))
        return
    check((a.shard is None)==(a.mode!="part") and (a.shard is None or 0<=a.shard<len(bins)),
          "Incorrect shard selection")
    work=Path.cwd()
    out=work/"results";out.mkdir(exist_ok=True)
    generated=work/"generated";build=work/"build";(build/"FleetHelpers").mkdir(parents=True,exist_ok=True)
    os.environ["LEAN_PATH"]=str(build)
    log=out/"commands.jsonl"
    def run(label,argv,cwd,must=True):
        argv=list(map(str,argv));tick=time.monotonic()
        process=subprocess.run(argv,cwd=cwd,capture_output=True,text=True)
        record=dict(label=label,cwd=str(cwd),argv=argv,exit=process.returncode,
                    seconds=round(time.monotonic()-tick,3),stdout=process.stdout,stderr=process.stderr)
        with log.open("a") as f:
            f.write(json.dumps(record,separators=(",",":"))+"\n")
        if must:
            check(process.returncode==0,label+" failed: "+(process.stdout+process.stderr)[-3000:])
        return process
    version=run("compiler",["lean","--version"],work).stdout.strip()
    check(req["lean_commit"] in version,"Compiler commit mismatch")
    run("materialize",[sys.executable,packet/"prepare_predecessor.py",packet,generated,"175",
                       "--expect-order",packet/"dependency-order.tsv.gz"],work)
    worker=(work/"worker-commit.txt").read_text().strip()
    check(re.fullmatch("[0-9a-f]{40}",worker),"Invalid worker commit")
    identity={"packet_tree":req["packet_tree"],"worker_commit":worker,"compiler":version,
              "request_git_blob":blob(a.request.read_bytes()),"dependency_order_sha256":req["dependency_order_sha256"]}
    present=set();prior={}
    def restore(label,expected,ids):
        folder=a.inputs/("predecessor175-"+label)
        manifest=json.loads((folder/"manifest.json").read_bytes())
        check(all(manifest.get(k)==v for k,v in identity.items()) and manifest["complete"] is True
              and manifest["label"]==label and manifest["parent_ids"]==ids,"Foreign or incomplete artifact "+label)
        check(manifest["prior_archives"]==({} if label=="foundation" else {"foundation":prior["foundation"]}),
              "Dependency archive mismatch "+label)
        o=manifest["oleans"]
        check(set(o)==expected and not present.intersection(o) and all(re.fullmatch("[0-9a-f]{64}",x) for x in o.values()),
              "Incorrect imported coverage "+label)
        archive=folder/"oleans.tar.zst"
        sha=digest(archive.read_bytes())
        check(sha==manifest["archive_sha256"],"Imported archive digest mismatch")
        restore_oleans(archive,o,build)
        present.update(o);prior[label]=sha
    if a.mode!="foundation":
        restore("foundation",base,[])
    if a.mode=="foundation":
        label="foundation";ids=[];required=base
    elif a.mode=="part":
        label=f"part-{a.shard}";ids=bins[a.shard];required=set.union(*(parents[i] for i in ids))
    else:
        for j,ids in enumerate(bins):
            restore(f"part-{j}",set.union(*(parents[i] for i in ids)),ids)
        label="cohort";ids=sorted(parents);required=cohort
    own={};missing={}
    for name,(oid,deps) in rows.items():
        if name not in required:
            continue
        rel=Path("FleetHelpers")/(name+".lean");source=generated/rel
        check(blob(source.read_bytes())==oid,"Unexpected source "+name)
        for dep in deps:
            if dep not in present:
                missing[name]="dependency "+dep+" unavailable";break
        if name in missing:
            continue
        target=build/"FleetHelpers"/(name+".olean")
        result=run(name,["lean","-j1","-DElab.async=false","-DwarningAsError=true","--json",
                         "-o",target,rel],generated,False)
        if result.returncode!=0:
            missing[name]=f"compiler exit {result.returncode}"
            print(name,missing[name],(result.stdout+result.stderr)[-500:],flush=True)
            continue
        own[name]=digest(target.read_bytes());present.add(name)
    if a.mode=="foundation":
        exports=[("PairDegreeFrontier","FleetHelpers.PairDegreeFrontier.classify"),
                 ("PairClassificationCohort","FleetHelpers.PairClassificationCohort.of_mask"),
                 ("PairClassificationTerminal","FleetHelpers.PairClassificationTerminal.refute")]
    elif a.mode=="part":
        exports=[(f"ThirteenE175P{i:04d}Shape",f"FleetHelpers.ThirteenE175P{i:04d}.checked") for i in ids]
    else:
        exports=[("ThirteenE175Classification",req["target"])]
    imports=["import FleetHelpers."+m for m,d in exports if m in own]
    names=[d for m,d in exports if m in own]
    footprints={}
    if names:
        audit=out/"PredecessorAudit.lean"
        audit.write_text("\n".join(imports+["#print axioms "+d for d in names])+"\n")
        logs=run("audit",["lean","-j1","-DElab.async=false","-DwarningAsError=true","--json",audit.name],out)
        messages=[json.loads(x) for x in logs.stdout.splitlines() if x.strip()]
        for line,name in enumerate(names,len(imports)+1):
            found=[x.get("data","").strip() for x in messages if x.get("severity")=="information"
                   and x.get("pos",{}).get("line")==line]
            check(len(found)==1,"No unique axiom audit for "+name)
            if found[0]==f"'{name}' does not depend on any axioms":
                axs=[]
            else:
                m=re.fullmatch("'"+re.escape(name)+r"' depends on axioms: \[([^\]]*)\]",found[0])
                check(m is not None,"Unexpected axiom report "+name)
                axs=[v.strip() for v in m[1].split(",") if v.strip()]
            check(set(axs)<={"propext","Quot.sound","Classical.choice"},"Unapproved axiom "+name)
            footprints[name]=axs
    archive=out/"oleans.tar.zst"
    contents="".join("FleetHelpers/"+name+".olean\n" for name in sorted(own))
    subprocess.run(["tar","--sort=name","--mtime=@0","--owner=0","--group=0","--numeric-owner",
                    "--zstd","-cf",str(archive),"-T","-"],input=contents,cwd=build,text=True,check=True)
    complete=set(own)==required and len(footprints)==len(exports) and not missing
    result=dict(identity,label=label,parent_ids=ids,oleans=own,prior_archives=prior,
                archive_sha256=digest(archive.read_bytes()),missing=missing,footprints=footprints,complete=complete)
    (out/"manifest.json").write_text(json.dumps(result,sort_keys=True,indent=2)+"\n")
    check(complete,f"Incomplete proof: {len(required-set(own))} missing modules")


if __name__=="__main__":
    main()
