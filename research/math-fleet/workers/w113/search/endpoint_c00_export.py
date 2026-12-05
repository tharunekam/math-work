"""Watch three disjoint sources for the first complete C00 proof, then register its checked canonical export."""
import argparse
from functools import lru_cache
import hashlib
import json
import lzma
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import tarfile
import re
import time

import endpoint_frontier as ep
import endpoint_c00_successor as successor
import endpoint_c00_capture as capture
from compile_hosted_cell import IndexedNodes

ROOT = Path("research/math-fleet/workers/w113")
SEARCH = ROOT / "search"
EXPORT = SEARCH / "endpoint-c00-export"
MARKER = EXPORT / "whole-cell-export.json"
REQUEST = "endpoint-c00-export-request.json"
SLOTS = (3, 4, 2787, 2833, 2834)
ROUTES = ("original", "baseline", "successor")
SOURCE_RUNS = (47494297501, 47492099404, 47499625721)
MAX_GIT_PART = 80 << 20
TOOLS = ("endpoint_c00_export.py", "original_c00.py", "compile_hosted_cell.py", "package_hosted_cell.py",
         "stream_split_emitted.py", "audit_hosted_modules.py", "audit_hosted_arity.py",
         "endpoint_frontier.py", "endpoint_c00_successor.py", "endpoint_cone_arithmetic.py")
HERE = ep.HERE


def digest(path):
    with path.open("rb") as source:
        return hashlib.file_digest(source, "sha256").hexdigest()


def git(*args, data=None, env=None, check=True):
    return subprocess.run(["git", *map(str, args)], input=data, stdout=subprocess.PIPE,
                          stderr=subprocess.PIPE, env=env, check=check, timeout=900)


OVERLAY = SEARCH / "endpoint-n3-overlay"
def effective_original(head,slot):
    source=original_path(slot)
    if slot!=3:return source,None
    raw=ep.load_at(head,OVERLAY/"complete.json")
    if raw is None:return source,None
    marker=json.loads(raw);path=OVERLAY/"node3.json.xz"
    ep.require(marker["source_run"]==SOURCE_RUNS[0] and marker["pending"]==0 and marker["source_blob"]==ep.git_oid(head,source)
               and marker["node3_path"]==str(path) and marker["node3_blob"]==ep.git_oid(head,path)
               and re.fullmatch(r"[a-f0-9]{64}",marker["node3_sha256"]) is not None,
               "invalid terminal N3 overlay")
    return path,marker

def original_path(slot):
    return SEARCH / "endpoint-cone-results" / "C00" / f"node{slot}.json.xz"


def load_file(head, path, target):
    oid = ep.git_oid(head, path)
    ep.require(oid is not None, f"missing immutable source {path}")
    target.parent.mkdir(parents=True, exist_ok=True)
    with target.open("wb") as stream:
        subprocess.run(["git", "cat-file", "blob", oid], stdout=stream, check=True, timeout=600)
    return {"path":str(path), "blob":oid, "sha256":digest(target), "bytes":target.stat().st_size}


@lru_cache(maxsize=128)
def metadata(oid):
    with tempfile.TemporaryDirectory() as tmp:
        path=Path(tmp)/"proof.json"
        child=subprocess.Popen(["git","cat-file","blob",oid],stdout=subprocess.PIPE)
        try:
            with lzma.open(child.stdout,"rb") as src,path.open("wb") as dst:
                shutil.copyfileobj(src,dst,1<<18)
        finally:
            child.stdout.close()
            ep.require(child.wait()==0,"cannot read checkpoint blob")
        idx=IndexedNodes(path)
        try:
            m=idx.metadata
            out={k:m[k] for k in ("archive","cell","shard","old","part","node","prior_sha256","transfer_sha256") if k in m}
            out["open"]=len(m["pending"])
            return out
        finally:
            idx.close()


def readiness(head):
    state={}
    if ep.git_oid(head,MARKER):return "registered",state
    counts=[]
    for n in SLOTS:
        path,_=effective_original(head,n)
        oid=ep.git_oid(head,path)
        if not oid:counts.append(None);continue
        m=metadata(oid)
        ep.require(m["cell"]==0 and m["node"]==n,"wrong original source card")
        counts.append(m["open"])
    state["original"]=counts
    if all(p==0 for p in counts):return "original",state
    old=[]
    for k in ep.SHARDS:
        oid=ep.git_oid(head,ep.state_file(0,k))
        if not oid:old.append(None);continue
        m=metadata(oid)
        ep.require(m["archive"]==ep.FROZEN_SHA and m["shard"]==k and m["cell"]==0,"wrong global input")
        old.append(m["open"])
    state["baseline"]=old
    if all(p==0 for p in old):return "baseline",state
    raw=ep.load_at(head,SEARCH/successor.TRANSFER)
    if raw is None:return None,state
    declared=json.loads(raw);fingerprint=ep.digest(raw);pending=[]
    ep.require(declared["parts_per_shard"]==successor.PARTS,"wrong transfer arity")
    for k,record in enumerate(declared["producers"]):
        for part in range(successor.PARTS):
            oid=ep.git_oid(head,successor.result_path(k,part))
            if oid is None:
                pending.append(max(0,(record["open_leaves"]+successor.PARTS-1-part)//successor.PARTS))
            else:
                m=metadata(oid)
                ep.require(m["old"]==k and m["part"]==part and m["transfer_sha256"]==fingerprint,"wrong successor ownership")
                pending.append(m["open"])
    ep.require(len(pending)==24,"missing producer families")
    state["successor"]=pending
    return ("successor" if all(x==0 for x in pending) else None),state


def set_outputs(**values):
    with open(os.environ["GITHUB_OUTPUT"],"a") as f:
        for key,value in values.items():print(f"{key}={value}",file=f)


def observe(args):
    deadline=time.monotonic()+args.seconds
    while True:
        head=ep.remote_head()
        route,counts=readiness(head)
        ep.atomic(args.out/"observed.json",ep.encode({"head":head,"route":route,"pending":counts}))
        print("C00 source availability",head,counts,flush=True)
        if route:
            set_outputs(outcome="registered" if route=="registered" else "ready",head=head,route=route)
            return
        try:
            done=all(capture.get(f"/actions/runs/{n}")["status"]=="completed" for n in SOURCE_RUNS)
        except OSError:
            done=False
        if done and counts.get("original",[None])[0] not in (None,0) and ep.git_oid(head,OVERLAY/"partial.json") is None:
            done=False
        if done:
            final=ep.remote_head()
            if final!=head:continue
            set_outputs(outcome="exhausted",head=head,route="")
            return
        if time.monotonic()>=deadline:
            set_outputs(outcome="waiting",head=head,route="")
            return
        time.sleep(150)


def broad_source(route,head,work,out):
    frozen=work/"frozen";frozen.mkdir();ep.load_inputs(frozen);base=ep.read_base(frozen,0)
    origins=[]
    if route=="baseline":
        states={}
        for k in ep.SHARDS:
            f=work/f"baseline-{k}.xz";origins.append(load_file(head,ep.state_file(0,k),f))
            with lzma.open(f,"rb") as stream:states[k]=json.load(stream)
        replay=ep.replay(base,states,frozen)
    else:
        imports=work/"inherited";mf=imports/successor.TRANSFER
        origins.append(load_file(head,SEARCH/successor.TRANSFER,mf))
        manifest=json.loads(mf.read_bytes())
        for rec in manifest["producers"]:
            p=Path(rec["source_path"])
            ep.require(not p.is_absolute() and ".." not in p.parts,"foreign transferred source")
            origins.append(load_file(head,SEARCH/p,imports/p))
        transfer,previous=successor.load_transfer(mf,base,imports)
        slices={}
        for k in ep.SHARDS:
            for part in range(successor.PARTS):
                p=successor.result_path(k,part)
                if ep.git_oid(head,p):
                    f=work/f"s{k}-{part}.xz";origins.append(load_file(head,p,f))
                    with lzma.open(f,"rb") as stream:slices[k,part]=json.load(stream)
        replay=successor.aggregate(base,previous,transfer,slices,frozen)
    ep.require(replay["whole_cell"] and replay["open_leaves"]==0,"partial proof cannot be exported")
    replay.update(branch_head=head,route=route,input_blobs=origins)
    receipt=out/"source-receipt.json";ep.atomic(receipt,ep.encode(replay))
    raw=frozen/"replay-cell00.json";ep.require(digest(raw)==replay["packet_sha256"],"source packet hash mismatch")
    with raw.open("rb") as src,lzma.open(out/"normalized-source.json.xz","wb",preset=3) as dst:
        shutil.copyfileobj(src,dst,1<<20)
    subprocess.run([sys.executable,"-S",str(HERE/"package_hosted_cell.py"),str(raw),str(receipt),str(out)],check=True)
    return origins,receipt


def original_source(head,work,out):
    ins=work/"originals";ins.mkdir();inputs=[]
    for n in SLOTS:
        path,overlay=effective_original(head,n);output=ins/f"node{n}.json.xz"
        inputs.append(load_file(head,path,output))
        if overlay:
            ep.require(digest(output)==overlay["node3_sha256"],"terminal overlay digest disagrees with final proof source")
            inputs.append(load_file(head,OVERLAY/"complete.json",work/"terminal-overlay-receipt.json"))
    norm=work/"normalized";norm.mkdir()
    env=dict(os.environ,W113_C00_CONES=str(ins),W113_C00_OUTPUT=str(norm),W113_C00_TEMP=str(work),
             W113_C00_MERGED_PACKET_XZ=str(out/"normalized-source.json.xz"))
    subprocess.run([sys.executable,"-S",str(HERE/"original_c00.py"),"--work",str(work),"--final",str(out)],
                   env=env,check=True)
    sr=out/"five-source-receipt.json";r=json.loads(sr.read_bytes())
    ep.require(r["whole_cell"] and r["open_leaves"]==0 and r["cell"]==0 and
               set(r["originals"])==set(map(str,SLOTS)),"incomplete original source receipt")
    ep.require(r["normalized_packet_xz"]["sha256"]==digest(out/"normalized-source.json.xz"),"normalized source archive mismatch")
    return inputs,sr


def checked_files(out,route,source_receipt):
    summary=json.loads(source_receipt.read_bytes())
    canonical=out/"H1Cell00-canonical.json.xz"
    compiled=out/"H1Cell00-compilation-receipt.json"
    literal=out/"literal-replay.json";modules=out/"modules.tar.xz"
    check=json.loads(compiled.read_bytes())
    ep.require(check["cell"]==0 and check["input_sha256"]==summary["packet_sha256"] and
               check["canonical_xz"]["sha256"]==digest(canonical),"canonical bytes do not match compilation")
    with lzma.open(out/"normalized-source.json.xz","rb") as stream:
        ep.require(hashlib.file_digest(stream,"sha256").hexdigest()==summary["packet_sha256"],"normalized source digest")
    with lzma.open(canonical,"rb") as stream:
        ep.require(hashlib.file_digest(stream,"sha256").hexdigest()==check["canonical_sha256"],"uncompressed canonical digest")
    audit=json.loads(literal.read_bytes())
    ep.require(audit["checked"]["C00"]["policies"]==summary["exact_endpoint_policies"] and audit["lean_sha256"]==check["lean_sha256"],"emitted literal source disagrees")
    ep.require(check["exact"]["policies"]==summary["exact_endpoint_policies"] and
               check["exact"]["endpoint_mixture"]+check["exact"].get("empty",0)==summary["closed_leaves"],"source counts")
    if route=="original":
        from audit_hosted_arity import audit as audit_arity
        with tempfile.TemporaryDirectory() as directory:
            with tarfile.open(modules) as archive:archive.extractall(directory,filter="data")
            arity=audit_arity(Path(directory))
        ep.require(arity["monolithic_sha256"]==check["lean_sha256"] and arity["arity_checked_policies"]==summary["exact_endpoint_policies"],"original module proof arity")
        report={"provenance":summary,"canonicalization":check,"literal_replay":audit,"proof_arity":arity,
                "modules":{"archive_sha256":digest(modules),"archive_bytes":modules.stat().st_size},"kernel_checked":False}
        lowering=out/"C00-original-lowering.json";ep.atomic(lowering,ep.encode(report))
        source_label="original"
    else:
        lowering=out/"C00-hosted-lowering.json";data=json.loads(lowering.read_bytes())
        ep.require(data["modules"]["archive_sha256"]==digest(modules),"module digest mismatch")
        source_label="hosted"
    return {EXPORT/"H1Cell00-canonical.json.xz":canonical, EXPORT/"normalized-source.json.xz":out/"normalized-source.json.xz",
            EXPORT/"source-receipt.json":source_receipt, EXPORT/"compilation-receipt.json":compiled,
            EXPORT/"literal-replay.json":literal, ROOT/"checks"/lowering.name:lowering,
            ROOT/"bridge"/f"H1C00-{source_label}-modules.tar.xz":modules}


def registered_parts(target,file,temporary,limit=MAX_GIT_PART):
    size=file.stat().st_size
    if size<=limit:return [(target,file)]
    pieces=[]
    with file.open("rb") as src:
        while True:
            piece=src.read(limit)
            if not piece:break
            n=len(pieces);seg=Path(str(target)+f".part{n:03}");f=temporary/f"{target.name}.part{n:03}"
            f.write_bytes(piece);pieces.append((seg,f))
    manifest={"reassemble":"concatenate parts in order","path":str(target),"sha256":digest(file),"bytes":size,
              "parts":[{"path":str(p),"sha256":digest(f),"bytes":f.stat().st_size} for p,f in pieces]}
    list_path=temporary/(target.name+".parts.json");ep.atomic(list_path,ep.encode(manifest))
    return pieces+[(Path(str(target)+".parts.json"),list_path)]


def publish(outputs,receipt,out):
    staged={}
    with tempfile.TemporaryDirectory() as tmp:
        parts_dir=Path(tmp)
        for target,file in outputs.items():
            copy=out/"artifact"/target;copy.parent.mkdir(parents=True,exist_ok=True)
            if not copy.exists():os.link(file,copy)
            pieces=registered_parts(target,file,parts_dir)
            receipt["delivery"][str(target)]={"sha256":digest(file),"bytes":file.stat().st_size,
                                              "git_paths":[str(p) for p,_ in pieces]}
            for remote,local in pieces:
                staged[remote]=git("hash-object","-w",local).stdout.decode().strip()
        marker=out/"whole-cell-export.json";ep.atomic(marker,ep.encode(receipt))
        ep.atomic(out/"artifact"/MARKER,ep.encode(receipt))
        staged[MARKER]=git("hash-object","-w",marker).stdout.decode().strip()
        for attempt in range(20):
            head=ep.remote_head()
            if ep.git_oid(head,MARKER):
                existing=json.loads(ep.load_at(head,MARKER))
                ep.require(existing["whole_cell"] and existing["open_leaves"]==0,"invalid prior registration")
                return head
            for path,oid in staged.items():
                prev=ep.git_oid(head,path)
                ep.require(prev is None or prev==oid,f"conflict at {path}; immutable worker file already exists")
            with tempfile.TemporaryDirectory() as index_dir:
                env=dict(os.environ,GIT_INDEX_FILE=str(Path(index_dir)/"index"))
                git("read-tree",head,env=env)
                for path,oid in staged.items():git("update-index","--add","--cacheinfo",f"100644,{oid},{path}",env=env)
                tree=git("write-tree",env=env).stdout.decode().strip()
                commit=git("commit-tree",tree,"-p",head,data=b"W113 register the complete canonical Vega13 C00 certificate\n").stdout.decode().strip()
                if git("push","--quiet","origin",f"{commit}:{ep.WORKER_REF}",check=False).returncode==0:return commit
            time.sleep(min(15,attempt+1))
    raise RuntimeError("W113 registration did not complete; full verified outputs are retained in the Actions artifact")


def build(args):
    where=ep.remote_head()
    if ep.git_oid(where,MARKER):
        ep.atomic(args.out/"whole-cell-export.json",ep.load_at(where,MARKER));return
    ep.require(re.fullmatch(r"[0-9a-f]{40}",args.head or "") is not None,"invalid nominated source revision")
    git("fetch","--quiet","--no-tags","--depth=1","--filter=blob:none","origin",args.head)
    ready,_=readiness(args.head)
    ep.require(ready==args.route,"immutable source is not complete")
    with tempfile.TemporaryDirectory() as temp:
        work=Path(temp)
        if args.route=="original":sources,sr=original_source(args.head,work,args.out)
        else:sources,sr=broad_source(args.route,args.head,work,args.out)
        outputs=checked_files(args.out,args.route,sr);summary=json.loads(sr.read_bytes())
        receipt={"schema":1,"cell":0,"whole_cell":True,"open_leaves":0,"route":args.route,"source_commit":args.head,
                 "source_packet_sha256":summary["packet_sha256"],"closed_leaves":summary["closed_leaves"],
                 "verified_policies":summary["exact_endpoint_policies"],"source_blobs":sources,"delivery":{},
                 "tool_commit":os.environ["GITHUB_SHA"],"action_run_id":int(os.environ["GITHUB_RUN_ID"]),
                 "compiler_files":{p:digest(HERE/p) for p in TOOLS},"kernel_checked":False}
        registered=publish(outputs,receipt,args.out)
        ep.atomic(args.out/"artifact"/"registered-commit.json",ep.encode({"commit":registered,"receipt":str(MARKER)}))
        print("Registered verified whole-cell packet",registered,flush=True)


def selftest():
    import original_c00
    leaves,branches=original_c00.topology()
    ep.require(set(leaves)==set(SLOTS) and len(branches)==6,"incorrect five-cone source skeleton")
    ep.require(all((HERE/p).is_file() for p in TOOLS),"incomplete compiler checkout")
    ep.require(git("hash-object",str(HERE/"audit_hosted_arity.py")).stdout.decode().strip()=="6a1ef52f317e51dc5242bf013c6931f53b34270a",
               "missing corrected mass-root arity audit")
    with tempfile.TemporaryDirectory() as tmp:
        t=Path(tmp);f=t/"data";f.write_bytes(b"abcdefgh")
        ps=registered_parts(Path("example"),f,t,3)
        ep.require(b"".join(p.read_bytes() for _,p in ps[:-1])==f.read_bytes() and
                   json.loads(ps[-1][1].read_bytes())["sha256"]==digest(f),"invalid multipart registry")
    ep.require(json.loads((HERE/REQUEST).read_bytes())=={"schema":1,"cell":0,"source_runs":list(SOURCE_RUNS),"revision":3},
               "incorrect one-time export request")


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("mode",choices=("observe","build","selftest"));p.add_argument("--seconds",type=int,default=14400)
    p.add_argument("--head");p.add_argument("--route",choices=ROUTES);p.add_argument("--out",type=Path,default=Path("export"))
    args=p.parse_args()
    if args.mode=="selftest":selftest();return
    ep.require(os.environ.get("GITHUB_REPOSITORY")=="tharunekam/math-work" and
               os.environ.get("GITHUB_REF")==ep.WORKER_REF,"unexpected publication target")
    args.out=args.out.resolve();args.out.mkdir(parents=True,exist_ok=True)
    if args.mode=="observe":observe(args)
    else:build(args)

if __name__=="__main__":
    main()
