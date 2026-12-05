"""Verify one bounded part of the frozen 4,974-parent order-13 positive classification."""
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

COMPILER="819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
GOAL="ThirteenE174Classification"
ORDER="6fe03431947e20de09e7666cb7244d3a53d28cfb5b3f364d5e0c69d9bc351fe3"
SEED_SHA="d387ee9a76d1acb03b807b8c56c398f4b3f38f84a84989c4c08acbc945ba1530"
SEED_RECEIPT="90392f7b52d0ed684d5afe2fde6e61bc91cc3d06"
ACCEPTED={"propext","Quot.sound","Classical.choice"}


def require(ok,message):
    if not ok:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def blob(data):
    return hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()


def write_json(path,obj):
    tmp=path.with_suffix(".tmp")
    tmp.write_text(json.dumps(obj,sort_keys=True,indent=2)+"\n")
    tmp.replace(path)


def compressed_members(path,select):
    proc=subprocess.Popen(["zstd","-qdc",str(path)],stdout=subprocess.PIPE)
    with proc.stdout,tarfile.open(fileobj=proc.stdout,mode="r|") as tar:
        for member in tar:
            if member.isfile() and select(member.name):
                yield member.name,tar.extractfile(member).read()
    require(proc.wait()==0,"Archive decompression failed")


def prepare_plan(packet,req):
    table=gzip.decompress((packet/"compact174/dependency-order.tsv.gz").read_bytes())
    require(sha(table)==ORDER==req["dependency_order_sha256"],"Source closure hash mismatch")
    rows={};base=set();cohort=set();parents={i:[] for i in range(4974)}
    for line in table.decode().splitlines():
        name,oid,imports=line.split("\t");deps=tuple(filter(None,imports.split(",")))
        require(name not in rows and set(deps)<=rows.keys() and re.fullmatch(r"[A-Za-z][A-Za-z0-9]*",name)
                and re.fullmatch("[0-9a-f]{40}",oid),"Invalid source plan "+name)
        rows[name]=(oid,deps)
        match=re.fullmatch(r"ThirteenE174P(\d{4})(?:Data|Sparse|Shape|(?:Data|Sparse)Chunk\d+|(?:Leaf|Branch)Block\d+)?",name)
        if match:
            parents[int(match[1])].append(name)
        elif name.startswith(GOAL):
            cohort.add(name)
        else:
            base.add(name)
    require(len(rows)==21870 and len(base)==44 and len(cohort)==332 and list(rows)[-1]==GOAL,"Unexpected module closure")
    census=json.loads(gzip.decompress((packet/"compact174/by-parent.json.gz").read_bytes()))
    require(len(census)==4974 and [r["index"] for r in census]==list(range(4974))
            and sum(r["leaves"] for r in census)==71690 and sum(r["listed"] for r in census)==1036,
            "Unexpected parent source census")
    # Tenths of CPU seconds: 0.6 per weighted leaf, 5.5 per geometric parent,
    # 0.2 per source process. These calibrate against the actual 146-leaf kernel trial.
    weight={}
    for r in census:
        i=r["index"];m=parents[i];p=f"ThirteenE174P{i:04d}"
        require(p in m and p+"Shape" in m and all(set(rows[x][1])<=base|set(m) for x in m),
                "Unexpected cross-parent dependency")
        weight[i]=6*r["leaves"]+55+2*len(m)
    k=req["shards"]
    require(1<=k<=80,"Invalid partition count")
    bins=[[] for _ in range(k)];load=[0]*k
    for i in sorted(parents,key=lambda p:(-weight[p],p)):
        pos=min(range(k),key=lambda t:(load[t],t))
        bins[pos].append(i);load[pos]+=weight[i]
    return rows,base,cohort,parents,[sorted(x) for x in bins],load


def source_files(packet,mode,ids,generated,unresolved):
    folder=generated/"FleetHelpers";folder.mkdir(parents=True,exist_ok=True)
    if mode=="foundation":
        for src in (packet/"support/FleetHelpers").glob("*.lean"):
            (folder/src.name).write_bytes(src.read_bytes())
    elif mode=="cohort":
        sys.path.insert(0,str(packet))
        from materialize_classifications import group_sources
        pieces=group_sources([f"ThirteenE174P{i:04d}" for i in range(4974)],174,GOAL,16)
        for s,content in pieces.items():
            (folder/(s+".lean")).write_text(content)
    elif unresolved:
        todo=[i for i in ids if any(s.startswith(f"ThirteenE174P{i:04d}") for s in unresolved)]
        # Remove the empty destination required by the materializer.
        folder.rmdir()
        cmd=[sys.executable,str(packet/"materialize_compact_174.py"),str(packet),str(generated),
             "--name","LocalPredecessor174"]
        for i in todo:cmd+=["--index",str(i)]
        return cmd
    return None


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("packet",type=Path);parser.add_argument("request",type=Path)
    parser.add_argument("mode",choices=["plan","foundation","part","cohort"])
    parser.add_argument("--shard",type=int);parser.add_argument("--inputs",type=Path,default=Path("parts"))
    parser.add_argument("--resume",type=Path,default=Path("prior"))
    args=parser.parse_args()
    packet=args.packet.resolve();req=json.loads(args.request.read_bytes())
    require(req["schema"]=="w67-predecessor174-kernel-v1" and req["lean_commit"]==COMPILER
            and req["target"]=="FleetHelpers."+GOAL+".classified","Unrecognized scope")
    rows,base,cohort,parents,bins,loads=prepare_plan(packet,req)
    if args.mode=="plan":
        print(json.dumps(dict(sources=len(rows),foundation=len(base),cohort=len(cohort),shards=len(bins),
            estimated_cpu_seconds=[x/10 for x in loads],parent_modules=[sum(len(parents[i]) for i in b) for b in bins],
            parent_counts=list(map(len,bins)),case4901_shard=next(i for i,b in enumerate(bins) if 4901 in b))))
        return
    require((args.shard is None)==(args.mode!="part") and (args.shard is None or 0<=args.shard<len(bins)),
            "Invalid part selection")
    ids=(bins[args.shard] if args.mode=="part" else list(parents) if args.mode=="cohort" else [])
    label=f"part-{args.shard}" if args.mode=="part" else args.mode
    required=set(m for i in ids for m in parents[i]) if args.mode=="part" else base if args.mode=="foundation" else cohort
    work=Path.cwd();out=work/"results";out.mkdir(exist_ok=True)
    build=work/"build";dest=build/"FleetHelpers";dest.mkdir(parents=True,exist_ok=True)
    generated=work/"generated"
    os.environ["LEAN_PATH"]=str(build)
    command_log=out/"commands.jsonl";progress=out/"compiled.jsonl"
    job_deadline=time.monotonic()+60*(int(req.get("budget_minutes",265))+35)
    def run(name,argv,cwd,must=True,limit=None):
        argv=list(map(str,argv));start=time.monotonic()
        try:
            p=subprocess.run(argv,cwd=cwd,text=True,capture_output=True,timeout=limit)
        except subprocess.TimeoutExpired as e:
            def dec(s):return s.decode(errors="replace") if isinstance(s,bytes) else (s or "")
            p=subprocess.CompletedProcess(argv,124,dec(e.stdout),dec(e.stderr)+"\nCompiler time budget expired.")
        rec=dict(label=name,cwd=str(cwd),argv=argv,exit=p.returncode,seconds=round(time.monotonic()-start,3),
                 stdout=p.stdout,stderr=p.stderr)
        with command_log.open("a") as f:f.write(json.dumps(rec,separators=(",",":"))+"\n")
        if must:require(p.returncode==0,name+" failed: "+(p.stdout+p.stderr)[-3000:])
        return p
    version=run("compiler",["lean","--version"],work).stdout.strip()
    require(COMPILER in version,"Wrong compiler")
    worker=(work/"worker-commit.txt").read_text().strip()
    require(re.fullmatch("[0-9a-f]{40}",worker),"Unknown worker commit")
    identity=dict(packet_tree=req["packet_tree"],compiler=version,order_sha256=ORDER,
                  driver_blob=blob(Path(__file__).read_bytes()),shards=len(bins))
    own={};present={};footprints={};current_parts={};provenance={};missing={}
    def publish(name,data,dependencies,via):
        require(name not in present and set(dependencies)==set(rows[name][1]) and
                all(present.get(k)==v for k,v in dependencies.items()),"Binary dependency mismatch "+name)
        val=sha(data);(dest/(name+".olean")).write_bytes(data);present[name]=val
        if name in required:
            rec=dict(source=rows[name][0],olean=val,deps=dependencies,via=via)
            own[name]=rec
            with progress.open("a") as f:f.write(json.dumps([name,rec],separators=(",",":"))+"\n")
    def restore_archive(folder,wanted,part_label,part_ids,complete,previous=False):
        obj=json.loads((folder/"manifest.json").read_bytes())
        require(all(obj.get(k)==v for k,v in identity.items()) and obj["label"]==part_label
                and obj["parent_ids"]==part_ids and (not complete or obj["complete"] is True),"Invalid part identity")
        check_sha=(req["restore"]["head_sha"] if previous else worker)
        require(obj["worker_commit"]==check_sha,"Wrong source commit for restored artifact")
        if not previous:
            require(obj["request_blob"]==blob(args.request.read_bytes()),"Wrong same-run request")
        if complete:
            expected_names=({"FleetHelpers.PairDegreeFrontier.classify","FleetHelpers.SparseNormalized.table_eq"}
                if part_label=="foundation" else {f"FleetHelpers.ThirteenE174P{i:04d}.checked" for i in part_ids})
            checked=obj["footprints"]
            require(set(checked)==expected_names and all(set(v)<=ACCEPTED for v in checked.values()),"Imported export audit incomplete")
        e=obj["oleans"];require(set(e)<=wanted and (not complete or set(e)==wanted),"Restored partition differs")
        p=folder/"oleans.tar.zst"
        require(sha(p.read_bytes())==obj["archive_sha256"],"Published artifact checksum mismatch")
        observed={}
        for item,data in compressed_members(p,lambda k:k.endswith(".olean")):
            m=Path(item).stem
            require(item==f"FleetHelpers/{m}.olean" and m in e and m not in observed
                    and e[m]["source"]==rows[m][0] and sha(data)==e[m]["olean"],"Invalid archived binary "+item)
            observed[m]=data
        require(set(observed)==set(e),"Missing OLean archive members")
        used=0
        for m in rows:
            if m not in observed:continue
            record=e[m]
            if m in present:
                require(present[m]==record["olean"],"Conflicting binary "+m);continue
            if previous and not all(present.get(k)==v for k,v in record["deps"].items()):
                continue
            publish(m,observed.pop(m),record["deps"],"prior "+obj["worker_commit"] if previous else part_label);used+=1
        provenance[("prior/" if previous else "same-run/")+part_label]=dict(archive_sha256=obj["archive_sha256"],rows=used)
        return obj["archive_sha256"]
    if args.mode!="foundation":
        current_parts["foundation"]=restore_archive(args.inputs/"predecessor174-foundation",base,"foundation",[],True)
    if args.mode=="cohort":
        for j,b in enumerate(bins):
            tag=f"part-{j}";group={m for i in b for m in parents[i]}
            current_parts[tag]=restore_archive(args.inputs/("predecessor174-"+tag),group,tag,b,True)
    # The capsule is pinned by both its complete digest and the source/kernel receipt.
    seed=packet/"cache/positive4901-4.33.1.tar.zst"
    require(sha(seed.read_bytes())==SEED_SHA,"Invalid source-verified seed capsule")
    sources={};oleans={};receipt=None
    for item,data in compressed_members(seed,lambda k:k.endswith((".lean",".olean")) or k=="receipt.json"):
        if item=="receipt.json":
            require(receipt is None and blob(data)==SEED_RECEIPT,"Wrong pilot receipt");receipt=json.loads(data)
        elif item.startswith("sources/FleetHelpers/") and item.endswith(".lean"):
            n=Path(item).stem;require(n not in sources,"Duplicate pilot source");sources[n]=blob(data)
        elif item.startswith("FleetHelpers/") and item.endswith(".olean"):
            n=Path(item).stem;require(n not in oleans,"Duplicate pilot OLean");oleans[n]=data
    require(receipt is not None and receipt["lean_version"]==version and set(receipt["records"])==set(oleans)==set(sources)
            and len(oleans)==82,"Incomplete pilot capsule")
    for n,rec in receipt["records"].items():
        require(rec["exit"]==0 and rec["source_blob"]==sources[n] and rec["olean_sha256"]==sha(oleans[n]),"Bad pilot record "+n)
    seed_hits=0
    for n,(oid,deps) in rows.items():
        if n not in required or n in present or sources.get(n)!=oid:continue
        rec=receipt["records"][n]
        if set(rec["deps"])!=set(deps) or any(present.get(k)!=v for k,v in rec["deps"].items()):continue
        publish(n,oleans[n],rec["deps"],"seed "+SEED_RECEIPT);seed_hits+=1
    provenance["seed"]=dict(archive_sha256=SEED_SHA,rows=seed_hits)
    if req.get("restore") and (args.resume/"manifest.json").exists():
        restore_archive(args.resume,required,label,ids,False,True)
    todo=required-set(own);cmd=source_files(packet,args.mode,ids,generated,todo)
    if cmd:run("materialize",cmd,work)
    stop=min(time.monotonic()+60*int(req.get("budget_minutes",265)),job_deadline-20*60)
    for n,(oid,deps) in rows.items():
        if n not in todo:continue
        if time.monotonic()>=stop:
            missing[n]="time budget";continue
        if any(d not in present for d in deps):
            missing[n]="dependency unavailable";continue
        rel=Path("FleetHelpers")/(n+".lean");source=generated/rel
        require(blob(source.read_bytes())==oid,"Generated source differs from frozen corpus "+n)
        result=run(n,["lean","-j1","-DElab.async=false","-DwarningAsError=true","--json","-o",
                      dest/(n+".olean"),rel],generated,False,limit=max(1,min(1800,stop-time.monotonic())))
        if result.returncode:
            missing[n]=f"compiler exit {result.returncode}";print(n,missing[n],(result.stdout+result.stderr)[-400:],flush=True)
            continue
        binary=(dest/(n+".olean")).read_bytes()
        publish(n,binary,{d:present[d] for d in deps},"compiled")
    if args.mode=="foundation":
        exports=[("PairDegreeFrontier","FleetHelpers.PairDegreeFrontier.classify"),
                 ("SparseNormalized","FleetHelpers.SparseNormalized.table_eq")]
    elif args.mode=="part":
        exports=[(f"ThirteenE174P{i:04d}Shape",f"FleetHelpers.ThirteenE174P{i:04d}.checked") for i in ids]
    else:
        exports=[(GOAL,req["target"])]
    ready=[(m,d) for m,d in exports if m in own]
    # Auditing small import groups bounds peak memory while retaining every receipt.
    for offset in range(0,len(ready),12):
        group=ready[offset:offset+12];audit=out/f"Audit{offset//12:03d}.lean"
        if time.monotonic()>=job_deadline:
            missing[audit.stem]="audit time budget";continue
        audit.write_text("\n".join(["import FleetHelpers."+m for m,_ in group]+["#print axioms "+d for _,d in group])+"\n")
        reply=run(audit.stem,["lean","-j1","-DElab.async=false","-DwarningAsError=true","--json",audit.name],out,False,limit=max(1,min(900,job_deadline-time.monotonic())))
        if reply.returncode:
            missing[audit.stem]=f"audit exit {reply.returncode}";continue
        ms=[json.loads(x) for x in reply.stdout.splitlines() if x.strip()]
        for line,(_,d) in enumerate(group,len(group)+1):
            hits=[x["data"].strip() for x in ms if x.get("severity")=="information" and x.get("pos",{}).get("line")==line]
            require(len(hits)==1,"No unique axiom report "+d)
            if hits[0]==f"'{d}' does not depend on any axioms":
                axs=[]
            else:
                ma=re.fullmatch("'"+re.escape(d)+r"' depends on axioms: \[([^\]]*)\]",hits[0])
                require(ma is not None,"Unknown axiom report "+d);axs=[x.strip() for x in ma[1].split(",") if x.strip()]
            require(set(axs)<=ACCEPTED,"Unexpected axiom "+d);footprints[d]=axs
    archive=out/"oleans.tar.zst";members="".join("FleetHelpers/"+n+".olean\n" for n in sorted(own))
    subprocess.run(["tar","--sort=name","--mtime=@0","--owner=0","--group=0","--numeric-owner",
                    "--zstd","-cf",str(archive),"-T","-"],input=members,cwd=build,text=True,check=True)
    complete=set(own)==required and len(footprints)==len(exports) and not missing
    manifest=dict(identity,label=label,parent_ids=ids,worker_commit=worker,request_blob=blob(args.request.read_bytes()),
        oleans=own,archive_sha256=sha(archive.read_bytes()),prior_archives=current_parts,reused=provenance,
        missing=missing,footprints=footprints,complete=complete)
    write_json(out/"manifest.json",manifest)
    require(complete,f"Unfinished {label}: {len(required-set(own))} unproved modules")


if __name__=="__main__":
    main()
