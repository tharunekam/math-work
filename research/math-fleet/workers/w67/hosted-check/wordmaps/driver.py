#!/usr/bin/env python3
"""Run and reconcile the immutable Erdős 712 positive-map corpus in GitHub Actions."""
import argparse
import hashlib
import json
import os
import shutil
import subprocess
import sys
import tarfile
from pathlib import Path

WORK = Path("work").resolve()
INPUT = WORK / "inputs"
RESULT = WORK / "result"
OUT = Path("upload").resolve()
REPO = "tharunekam/math-work"
BRANCH = "refs/heads/research/math-fleet/w67"
PREFIX = "research/math-fleet/workers/w67/hosted-check/wordmaps"
REQUEST = Path(PREFIX) / "request.json"
REQ = json.loads(REQUEST.read_text())
SOURCE = INPUT / "source"
BASE = INPUT / "foundation"
CACHE = INPUT / "cache.tar.zst"
RUNNER = INPUT / "runner.py"
CORE = ("WordRelabel", "WordRelabelCorpus")
SHARDS = {"priority": 4, "remaining": 12}

def require(ok, what):
    if not ok:
        raise ValueError(str(what))

def run(argv, **opts):
    return subprocess.run([str(x) for x in argv], check=True, **opts)

def sha(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()

def git_blob(data):
    return hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()

def load(path):
    return json.loads(path.read_bytes())

def save(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, sort_keys=True, separators=(",",":"))+"\n")

def context():
    env=os.environ
    require(env["GITHUB_REPOSITORY"]==REPO and env["GITHUB_REF"]==BRANCH, "incorrect repository/ref")
    head=run(["git","rev-parse","HEAD"],capture_output=True,text=True).stdout.strip()
    require(head==env["GITHUB_SHA"],"checkout differs from run revision")
    return {"repository":REPO,"ref":BRANCH,"head":head,"run_id":int(env["GITHUB_RUN_ID"]),
            "request_sha256":sha(REQUEST),"driver_sha256":sha(Path(__file__))}

def compressed(source, destination):
    destination.parent.mkdir(parents=True,exist_ok=True)
    run(["tar","--sort=name","--mtime=@0","--owner=0","--group=0","--numeric-owner",
         "-I","zstd -q -3 -T2","-cf",destination,"-C",source,"."])

def unpack(packet, destination):
    """Payloads are hash-checked before extracting. Reject links, devices and traversal."""
    destination.mkdir(parents=True,exist_ok=True)
    process=subprocess.Popen(["zstd","-qdc",str(packet)],stdout=subprocess.PIPE)
    try:
        with tarfile.open(fileobj=process.stdout,mode="r|") as archive:
            for m in archive:
                p=Path(m.name)
                require(not p.is_absolute() and ".." not in p.parts and (m.isdir() or m.isfile()),m.name)
                if not p.parts:continue
                dst=destination/p
                if m.isdir():
                    dst.mkdir(parents=True,exist_ok=True);continue
                require(not dst.exists(),"duplicate archive member "+m.name)
                dst.parent.mkdir(parents=True,exist_ok=True)
                with archive.extractfile(m) as src, dst.open("xb") as out:
                    shutil.copyfileobj(src,out)
                dst.chmod(0o755 if m.mode & 0o111 else 0o644)
        require(process.wait()==0,"invalid compressed payload")
    finally:
        if process.poll() is None:
            process.kill();process.wait()

def export_packet(folder, label, ctx):
    OUT.mkdir(parents=True,exist_ok=True)
    packet=OUT/"payload.tar.zst"
    compressed(folder,packet)
    digest=sha(packet)
    save(OUT/"wire.json",{**ctx,"label":label,"attempt":int(os.environ["GITHUB_RUN_ATTEMPT"]),
                          "payload_sha256":digest,"bytes":packet.stat().st_size})
    with open(os.environ["GITHUB_OUTPUT"],"a") as f:
        print("payload_sha256="+digest,file=f)

def restore(directory, destination, label, ctx, expected=None):
    stamp=load(directory/"wire.json");packet=directory/"payload.tar.zst"
    require(all(stamp.get(k)==v for k,v in ctx.items()),"foreign run/commit envelope")
    require(stamp["label"]==label and 1<=stamp["attempt"]<=int(os.environ["GITHUB_RUN_ATTEMPT"]),label)
    require(stamp["bytes"]==packet.stat().st_size,label)
    require(sha(packet)==stamp["payload_sha256"] and (not expected or expected==stamp["payload_sha256"]),label)
    unpack(packet,destination)
    return stamp

def prepare(ctx):
    require(REQ["rows"]==65736 and REQ["priority"]["rows"]==1036 and REQ["remaining"]["rows"]==64700,"unexpected request")
    require(REQ["priority"]["shards"]==4 and REQ["remaining"]["shards"]==12,"matrix/request mismatch")
    INPUT.mkdir(parents=True);build=WORK/"build";build.mkdir()
    obj=WORK/"git";run(["git","init","--bare","-q",obj])
    prefix=["git","--git-dir="+str(obj)]
    oids=[REQ["runner"],REQ["toolchain"]["bootstrap"],*(x["blob"] for x in REQ["packets"].values())]
    run([*prefix,"fetch","-q","--depth=1","--no-tags","https://github.com/"+REPO+".git",*oids])
    def read(oid):
        data=run([*prefix,"cat-file","blob",oid],capture_output=True).stdout
        require(git_blob(data)==oid,oid);return data
    RUNNER.write_bytes(read(REQ["runner"]))
    for name,record in REQ["packets"].items():
        data=read(record["blob"]);path=INPUT/(name+".tar.zst");path.write_bytes(data)
        require(len(data)==record["bytes"] and sha(path)==record["sha256"],name)
        if name!="cache":
            unpack(path,INPUT/name);path.unlink()
    bootstrap=build/"bootstrap.py";bootstrap.write_bytes(read(REQ["toolchain"]["bootstrap"]))
    run([sys.executable,"-I",bootstrap],cwd=build)
    require(sha(build/"release.tar.zst")==REQ["toolchain"]["release_sha256"],"wrong SDK release")
    shutil.move(build/"lean-4.33.1-linux",INPUT/"sdk")
    lean=run([INPUT/"sdk/bin/lean","--version"],capture_output=True,text=True).stdout.strip()
    require(REQ["toolchain"]["commit"] in lean and sha(SOURCE/"manifest.json")==REQ["manifest_sha256"],"initial pins")
    save(INPUT/"input-receipt.json",{**ctx,"lean":lean,"release":REQ["toolchain"],"packets":REQ["packets"],
                                     "retained_files":len((build/"core-files.txt").read_text().splitlines())})
    export_packet(INPUT,"inputs",ctx)

def kernel_env():
    home=WORK/"offline-home";home.mkdir(exist_ok=True,parents=True)
    return {"HOME":str(home),"LANG":"C.UTF-8","LC_ALL":"C.UTF-8",
            "PATH":str(INPUT/"sdk/bin")+":/usr/bin:/bin","PYTHONNOUSERSITE":"1"}

def manifest():
    require(sha(SOURCE/"manifest.json")==REQ["manifest_sha256"],"source index digest")
    return load(SOURCE/"manifest.json")

def targets(scope):
    rows=manifest()["stages"]
    return ",".join(f"{s['n']}:{s['edges']}" for s in rows if (s["n"]==13)==(scope=="priority"))

def checked(args, directory, *more):
    opts=[sys.executable,"-I",RUNNER,args.mode,"--source",SOURCE,"--foundation",BASE,"--out",directory,
          "--shards",str(SHARDS[args.scope]),"--targets",targets(args.scope),"--known-cache",CACHE,*more]
    with (WORK/"kernel.log").open("a") as log:
        run(opts,env=kernel_env(),stdout=log,stderr=subprocess.STDOUT)

def leaf(args,ctx):
    checked(args,RESULT,"--index",str(args.index))
    export_packet(RESULT,f"{args.scope}-leaf-{args.index}",ctx)

def joined(args,ctx):
    dirs=[];stamps={}
    for i in range(SHARDS[args.scope]):
        name=f"{args.scope}-leaf-{i}"; dest=WORK/"shards"/str(i)
        where=Path("incoming")/f"w67-maps-{ctx['run_id']}-{name}"
        stamps[name]=restore(where,dest,name,ctx);dirs.append(dest)
    checked(args,RESULT,*dirs)
    result=load(RESULT/"receipt.json")
    expected=1036 if args.scope=="priority" else 64700
    require(result["kernel_checked_rows"]==expected and result["complete_corpus"] is False,args.scope)
    evidence=RESULT/"evidence";evidence.mkdir()
    for i,source in enumerate(dirs):
        shutil.copyfile(source/"receipt.json",evidence/f"shard-{i}.json")
    save(evidence/"input-envelopes.json",stamps)
    export_packet(RESULT,args.scope+"-joined",ctx)

def combine(ctx):
    table=manifest(); rows=table["source_modules"]
    members={r["name"]:r for r in rows if not r["name"].startswith("NativeMapsPilot")}
    wanted={f"{s['n']}:{s['edges']}":s for s in table["stages"]}
    require(sum(x["count"] for x in wanted.values())==65736,"stage totals")
    unique=set();stages={};per_source={};shard_hashes={};evidence=RESULT/"evidence"
    result_oleans=RESULT/"FleetHelpers";result_oleans.mkdir(parents=True)
    # Reconcile the two already kernel-audited scopes to the original manifest.
    for scope in ("priority","remaining"):
        d=WORK/(scope+"-joined")
        wire=restore(Path("incoming")/scope,d,scope+"-joined",ctx,os.environ[scope.upper()+"_SHA"])
        receipt=load(d/"receipt.json")
        expected_stages={k:v for k,v in wanted.items() if (v["n"]==13)==(scope=="priority")}
        require(set(receipt["stage_audits"])==set(expected_stages) and receipt["mode"]=="join",scope)
        require(receipt["manifest"]==REQ["manifest_sha256"] and receipt["shards"]==SHARDS[scope],scope)
        require(receipt["kernel_checked_rows"]==sum(s["count"] for s in expected_stages.values()),scope)
        leaf_members=[r for r in rows if r["name"] in members and (r["old_vertices"]==12)==(scope=="priority") and r["imports"]==["WordRelabelCorpus"]]
        expected_names={r["name"] for r in leaf_members}
        require(set(receipt["leaf_hashes"])==expected_names and not (unique & expected_names),scope)
        require(sum(r["rows"] for r in leaf_members)==receipt["kernel_checked_rows"],scope)
        package_hashes=[]
        for i in range(SHARDS[scope]):
            rp=d/"evidence"/f"shard-{i}.json";rr=load(rp);package_hashes.append(sha(rp))
            subset=[r["name"] for r in leaf_members[i::SHARDS[scope]]]
            require(rr["index"]==i and rr["completed"]==subset and set(rr["compile"])==set(subset)|set(CORE),scope)
            require(rr["lean"]==receipt["lean"] and rr["manifest"]==receipt["manifest"] and rr["foundation"]==receipt["foundation"] and rr["targets"]==receipt["targets"] and rr["shards"]==receipt["shards"],scope)
            for n in subset:
                r=rr["compile"][n]
                require(r["exit"]==0 and r["source"]==members[n]["blob"] and r["olean"]==receipt["leaf_hashes"][n],n)
        require(sorted(package_hashes)==receipt["shard_receipt_sha256"],scope)
        shard_hashes[scope]=sorted(package_hashes)
        for n,r in receipt["compile"].items():
            require(r["exit"]==0 and (n in CORE or r["source"]==members[n]["blob"]),n)
        combined={**receipt["leaf_hashes"],**{n:r["olean"] for n,r in receipt["compile"].items()}}
        for n,h in combined.items():
            p=d/"FleetHelpers"/(n+".olean");require(sha(p)==h,n);q=result_oleans/p.name
            if q.exists():require(n in CORE and sha(q)==h,n)
            else:os.link(p,q)
            if n not in CORE:
                require(n not in per_source,n);per_source[n]=h
        unique.update(expected_names);stages.update(receipt["stage_audits"])
        (evidence/scope).mkdir(parents=True);shutil.copyfile(d/"receipt.json",evidence/scope/"join.json")
        shutil.copytree(d/"evidence",evidence/scope/"shards")
        save(evidence/scope/"join-envelope.json",wire)
    require(set(per_source)==set(members) and set(stages)==set(wanted),"full source membership")
    # The release-wide import roots must all use the reconciled union of OLeans.
    f=load(BASE/"receipt.json");foundation=[]
    for n,r in f["records"].items():
        p=BASE/"FleetHelpers"/(n+".olean");q=result_oleans/p.name
        require(not q.exists() and r["exit"]==0 and sha(p)==r["olean_sha256"],n)
        q.symlink_to(p);foundation.append(q)
    env=kernel_env();env["LEAN_PATH"]=str(RESULT)
    audits={}
    for key,s in wanted.items():
        root=s["root"];old=stages[key]
        require(old["rows"]==s["count"] and old["root"]==root,key)
        if root is None:
            require(s["count"]==0,key);audits[key]=old;continue
        decl="FleetHelpers."+root+".checked";file=WORK/"WholeCorpus.lean"
        source="import FleetHelpers."+root+"\n#print axioms "+decl+"\n";file.write_text(source)
        cmd=["lean","-j1","-DElab.async=false","-DwarningAsError=true",str(file)]
        r=run(cmd,env=env,cwd=SOURCE,capture_output=True,text=True)
        require(not r.stderr and old["exit"]==0 and r.stdout==old["stdout"],key)
        plain=r.stdout.strip();prefix="'"+decl+"' depends on axioms: ["
        require(plain=="'"+decl+"' does not depend on any axioms" or
                (plain.startswith(prefix) and plain.endswith("]") and set(plain[len(prefix):-1].split(", "))<={"propext","Quot.sound","Classical.choice"}),key)
        audits[key]={"root":root,"rows":s["count"],"source":source,"command":cmd,"exit":0,"stdout":r.stdout}
    for p in foundation:p.unlink()
    require(sum(x["rows"] for x in audits.values())==65736,"whole kernel count")
    save(RESULT/"receipt.json",{**ctx,"schema":"w67-native-wordmap-complete-v1","complete_corpus":True,
        "kernel_checked_rows":65736,"order13":1036,"orders6_to12":64700,"lean_version":f["lean_version"],
        "source_manifest_sha256":REQ["manifest_sha256"],"original_artifacts":REQ["packets"],"runner_git_oid":REQ["runner"],
        "unique_leaves":len(unique),"eligible_modules":len(members),"olean_sha256":per_source,
        "shard_receipt_sha256":shard_hashes,"stage_import_audits":audits})
    export_packet(RESULT,"complete",ctx)

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("mode",choices=["prepare","leaf","join","combine"])
    parser.add_argument("scope",nargs="?",choices=tuple(SHARDS))
    parser.add_argument("index",nargs="?",type=int,default=0)
    args=parser.parse_args();ctx=context();WORK.mkdir(exist_ok=True)
    if args.mode=="prepare":return prepare(ctx)
    restore(Path("prepared"),INPUT,"inputs",ctx,os.environ["INPUT_SHA"])
    require(load(INPUT/"input-receipt.json")["head"]==ctx["head"],"source checkout mismatch")
    require(git_blob(RUNNER.read_bytes())==REQ["runner"],"different verified runner")
    if args.mode=="leaf":leaf(args,ctx)
    elif args.mode=="join":joined(args,ctx)
    else:combine(ctx)

if __name__=="__main__":
    main()
