"""Apply registered endpoint grafts only after authentication of the terminal N3 producer. Never starts discovery."""
import argparse
import hashlib
import json
import lzma
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time
import zipfile
from functools import lru_cache
import endpoint_frontier as ep
import endpoint_cones as cones
from compile_hosted_cell import IndexedNodes
from endpoint_c00_capture import get

RUN = 47494297501
SEARCH = Path("research/math-fleet/workers/w113/search")
BRANCH = "research/math-fleet/w113"
ORIG = SEARCH/"endpoint-cone-results/C00/node3.json.xz"
OVER = SEARCH/"endpoint-n3-overlay"
REG = SEARCH/"n3-graft-bundles/n3-graft-registry.json"
RUNPATH = ".github/workflows/w113-original-cones.yml"
REPORT = Path("terminal-graft-artifact")


def git(*args, data=None, env=None, check=True):
    return subprocess.run(["git",*map(str,args)],input=data,capture_output=True,env=env,check=check,timeout=900)


def value(*args, **kw):
    return git(*args,**kw).stdout.decode().strip()


def digest(path):
    with path.open("rb") as f:return hashlib.file_digest(f,"sha256").hexdigest()


def check(ok, msg):
    if not ok:raise ValueError(msg)


def immutable(part, head, target):
    oid=ep.git_oid(head,part);check(oid is not None,"missing registered input "+str(part))
    with target.open("wb") as f:subprocess.run(["git","cat-file","blob",oid],stdout=f,check=True)
    check(value("hash-object",target)==oid,"Git object readback mismatch")
    return oid


class Indexed(IndexedNodes):
    def keys(self):return self.offsets.keys()
    def __contains__(self,k):return k in self.offsets


def index(compressed,target):
    with lzma.open(compressed,"rb") as src,target.open("wb") as dst:shutil.copyfileobj(src,dst,1<<20)
    return Indexed(target)


def capture(run, work):
    jobs=get(f"/actions/runs/{RUN}/jobs?per_page=100")["jobs"]
    urls=[j for j in jobs if j["name"]=="Cell 0 original node 3"]
    check(len(urls)==1 and urls[0]["status"]=="completed" and urls[0]["run_id"]==RUN,
          "the distinct N3 producer has not terminated")
    artifact_name=f"w113-original-cell0-node3-{run['run_attempt']}"
    rows=get(f"/actions/runs/{RUN}/artifacts?per_page=100")["artifacts"]
    matches=[a for a in rows if not a["expired"] and a["name"]==artifact_name]
    check(len(matches)==1,"missing terminal original cone artifact")
    a=matches[0];target=work/"original-terminal.zip"
    with target.open("wb") as dst:
        subprocess.run(["gh","api",f"repos/tharunekam/math-work/actions/artifacts/{a['id']}/zip"],stdout=dst,check=True)
    check(a["size_in_bytes"]==target.stat().st_size and a["digest"]=="sha256:"+digest(target),"wrong original artifact bytes")
    src=work/"terminal-node3.json.xz"
    with zipfile.ZipFile(target) as z:
        check(z.testzip() is None,"damaged original artifact")
        with z.open("node3.json.xz") as i,src.open("wb") as o:shutil.copyfileobj(i,o,1<<19)
        receipt=json.loads(z.read("arithmetic-receipt.json"))
    check(receipt["cell"]==0 and receipt["w22_node"]==3 and receipt["compressed_sha256"]==digest(src),
          "original arithmetic receipt disagrees with its archived search state")
    return src,target,receipt,{"id":a["id"],"sha256":a["digest"],"job":urls[0]["id"],"run":RUN,
                              "conclusion":urls[0]["conclusion"],"launch":run["head_sha"]}


def register(files,base_oid,registry_oid,original_oid):
    objects={p:value("hash-object","-w",f) for p,f in files.items()}
    for i in range(20):
        h=ep.remote_head()
        check(ep.git_oid(h,ORIG)==original_oid,"terminal original producer changed after handoff")
        if ep.git_oid(h,OVER/"complete.json"):return h
        old=ep.git_oid(h,OVER/"partial.json")
        if old!=base_oid or ep.git_oid(h,REG)!=registry_oid:
            print("A newer immutable graft registry or partial packet superseded this calculation.",flush=True)
            return None
        with tempfile.TemporaryDirectory() as t:
            env=dict(os.environ,GIT_INDEX_FILE=str(Path(t)/"index"))
            git("read-tree",h,env=env)
            raw=b"".join(f"100644 {oid}\t{p}\n".encode() for p,oid in sorted(objects.items(),key=lambda z:str(z[0])))
            git("update-index","--index-info",data=raw,env=env);tree=value("write-tree","--missing-ok",env=env)
            c=value("commit-tree",tree,"-p",h,data=b"Register replayed terminal N3 grafts without modifying the producer\n")
            if git("push","--quiet","origin",c+":refs/heads/"+BRANCH,check=False).returncode==0:return c
        time.sleep(min(i+1,12))
    raise RuntimeError("terminal overlay registration did not complete")


def replay(head,run):
    REPORT.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory() as d:
        t=Path(d);source,zipped,src_receipt,origin=capture(run,t)
        oid=value("hash-object",source)
        check(oid==ep.git_oid(head,ORIG),"terminal artifact differs from the final durable producer")
        oldblob=ep.git_oid(head,OVER/"partial.json");registry=ep.git_oid(head,REG)
        prior_source=source
        if oldblob:
            previous=json.loads(ep.load_at(head,OVER/"partial.json"))
            check(previous["source_blob"]==oid and previous["artifact"]==origin,"prior overlay uses a different terminal source")
            if previous["registry_blob"]==registry:return
            prior_source=t/"previous.json.xz";restored=immutable(OVER/"node3.json.xz",head,prior_source)
            check(restored==previous["node3_blob"] and digest(prior_source)==previous["node3_sha256"],"prior overlay bytes changed")
        # Checkout the actual registry, registered bundles, solver-independent helper, and frozen W22 ancestor at one commit.
        git("checkout","--quiet","--detach",head)
        check(value("hash-object",REG)==registry,"wrong graft registry checkout")
        if src_receipt["complete_original_cone"]:
            print("The authentic original cone is already complete.",flush=True)
            return
        output=t/"new.json.xz";graft=t/"graft-receipt.json"
        subprocess.run([sys.executable,"-S",str(SEARCH/"apply_n3_grafts.py"),"--source",str(prior_source),
                        "--registry",str(REG),"--output",str(output),"--receipt",str(graft)],check=True)
        new=index(output,t/"new.json");old=index(prior_source,t/"previous.json")
        try:
            check(len(new)>=len(old) and all(p in new.offsets and old[p]==new[p] for p in old),"graft changed a previously registered node")
            pins=t/"frozen";pins.mkdir();ep.load_inputs(pins);rows,route=cones.cone(cones.CORPUS,0,3)
            import endpoint_cone_arithmetic as ar
            ar.margin=lru_cache(512)(ar.margin.__wrapped__);ar.endpoint_matrix=lru_cache(512)(ar.endpoint_matrix.__wrapped__)
            exact=cones.inspect(new.metadata,0,3,rows,route)
            after=exact["remaining_paths"];before=len(old.metadata["pending"])
            check(after<=before,"overlay did not restrict the authentic frontier")
            if not after:check(exact["complete_original_cone"],"invalid closure")
            marker={"source_run":RUN,"terminal_sha":head,"source_blob":oid,"node3_path":str(OVER/"node3.json.xz"),
                    "node3_blob":value("hash-object",output),"node3_sha256":digest(output),"pending":after,"previous_pending":before,
                    "old_nodes":len(old),"new_nodes":len(new),"registry_blob":registry,"registry_path":str(REG),
                    "artifact":origin,"graft_receipt_sha256":digest(graft),"arithmetic":exact}
        finally:new.close();old.close()
        label="complete.json" if after==0 else "partial.json"
        marker_file=REPORT/label;ep.atomic(marker_file,ep.encode(marker))
        shutil.copyfile(graft,REPORT/"graft-receipt.json");ep.atomic(REPORT/"original-arithmetic-receipt.json",ep.encode(src_receipt))
        files={OVER/label:marker_file,OVER/"node3.json.xz":output,OVER/"graft-receipt.json":graft,
               OVER/"original-terminal.zip":zipped,OVER/"original-arithmetic-receipt.json":REPORT/"original-arithmetic-receipt.json"}
        commit=register(files,oldblob,registry,oid)
        ep.atomic(REPORT/"registration.json",ep.encode({"commit":commit,"pending":after,"changed_nodes":marker["new_nodes"]-marker["old_nodes"]}))
        print("Terminal overlay",commit,before,after,flush=True)


def main():
    deadline=time.monotonic()+280*60
    while True:
        head=ep.remote_head()
        if ep.git_oid(head,OVER/"complete.json"):return
        run=get(f"/actions/runs/{RUN}")
        check(run["head_branch"]==BRANCH and run["path"]==RUNPATH and run["id"]==RUN,"wrong original producer")
        if run["status"]=="completed" and ep.git_oid(head,REG) and ep.git_oid(head,SEARCH/"apply_n3_grafts.py"):
            replay(head,run);return
        if time.monotonic()>=deadline:raise TimeoutError("terminal producer or registered graft family is not available")
        time.sleep(90)


if __name__=="__main__":main()
