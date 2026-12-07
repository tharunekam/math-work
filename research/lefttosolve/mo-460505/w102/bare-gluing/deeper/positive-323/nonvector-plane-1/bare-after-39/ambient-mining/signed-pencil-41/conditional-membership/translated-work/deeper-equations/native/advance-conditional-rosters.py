"""Rebuild pinned conditional masks, then checkpoint native-host compatibility searches."""
import base64
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import sys
import time
from urllib.error import HTTPError, URLError
import zlib

HERE=Path(__file__).resolve().parent
GEOMETRY=HERE.parent
RUN=GEOMETRY.parent
MEM=RUN.parent
BASE=next(parent for parent in MEM.parents if parent.name=="positive-323")
BANK=BASE/"template-bank/joint-independent/global-cap/unique-native-gluing/forest-native"
REPO=Path.cwd().resolve()
WORKER="research/math-fleet/w102"
CASES=[104,115,123,124,126,142,144,145,153,154]
def imported(name,path):
    spec=importlib.util.spec_from_file_location(name,path);module=importlib.util.module_from_spec(spec);spec.loader.exec_module(module);return module
old=imported("pencil_checkpoint",RUN/"advance.py")
solve=imported("native_compatibility",HERE/"find-compatible-36.py")
def digest(raw):return hashlib.sha256(raw).hexdigest()
def small_tests():
    assert not solve.common_ok(7,0,6,6)
    assert not solve.common_ok(3,0,6,2)
    assert solve.common_ok(3,2,6,2) and solve.common_ok(3,0,4,0)
    groups=[[(1<<i,0,1,1)] for i in range(36)]
    domain,waves=solve.arc_consistency(groups);assert not waves and domain==[1]*36
    result,ids,_,_=solve.choose(groups,domain,[],40)
    assert result=="compatible-native-selection" and len(ids)==36
    frontier=[];nodes=0
    while True:
        status,witness,used,frontier=solve.choose(groups,domain,frontier,3)
        nodes+=used
        if status!="bounded-open":break
    assert (status,witness,nodes)==(result,ids,36)
    groups[1]=[(1,0,1,1)]
    restricted,waves=solve.arc_consistency(groups);assert waves and 0 in restricted
def check_saved(blob,t,segment,expected):
    q=json.loads(blob)
    assert q["specimen"]==323 and q["assumption"]==[41,t] and q["segment"]==segment
    assert q["mask_sha256"]==expected["full_mask_sha256"] and q["roster_sha256"]==solve.ROSTER_SHA
    assert q["status"] in {"compatible-native-selection","necessary-native-domain-exhausted","empty-necessary-native-support","bounded-open"}
    if q["status"]=="compatible-native-selection":assert len(q["native_rows"])==36 and q["all_pair_intersections_checked"]==630
    return q
def put(path,body,msg):
    assert str(path).startswith(str(HERE.relative_to(REPO)/"results")+"/") and path.suffix==".json"
    for attempt in range(12):
        try:old.api(path,{"branch":WORKER,"message":msg,"content":base64.b64encode(body).decode()})
        except HTTPError as err:
            if err.code not in (409,422,429,500,502,503,504):raise
        except (TimeoutError,URLError):pass
        saved=old.remote(path)
        if saved is not None:
            if saved!=body:raise RuntimeError("different content at immutable per-case checkpoint")
            return
        time.sleep(min(12,attempt+1))
    raise RuntimeError("failed to append and read back checkpoint")
def run(*args,cwd=None):
    subprocess.run([str(a) for a in args],cwd=cwd,check=True)
def main():
    assert os.environ["GITHUB_REPOSITORY"]=="tharunekam/math-work" and os.environ["GITHUB_REF"]=="refs/heads/"+WORKER
    request=Path(sys.argv[1]).resolve();work=Path(sys.argv[2]).resolve();work.mkdir(parents=True,exist_ok=True)
    assert request.parent==HERE/"requests" and request.suffix==".json"
    cfg=json.loads(request.read_text());assert cfg["scope"]=="specimen323-ten-D41-native-collections" and cfg["cases"]==CASES
    max_segment=cfg["through_segment"];assert 1<=max_segment<=64 and cfg["nodes_per_segment"]==2048
    for path,pin in cfg["git_blobs"].items():
        assert (REPO/path).resolve().is_relative_to(REPO) and subprocess.check_output(["git","hash-object","--",path],text=True).strip()==pin
    small_tests()
    base=json.loads((BANK/"absolute-signed-638190.json").read_text())
    mask=zlib.decompress(base64.b64decode(base["bitmask_zlib_base64"],validate=True));assert digest(mask)=="2aaa9ad4d98fee222f6250fb2b511d83cf2ce206d494dc3f223b0121503cebd8"
    expected={r["value"]:r for r in json.loads((GEOMETRY/"projected-signed-census.json").read_text())};assert list(expected)==CASES
    bank=work/"native.bin";ready=False
    for t in CASES:
        prior=None;physical=False
        for segment in range(1,max_segment+1):
            relative=HERE.relative_to(REPO)/"results"/f"D41-{t}"/f"segment-{segment:03d}.json"
            existing=old.remote(relative)
            if existing is not None:
                prior=check_saved(existing,t,segment,expected[t])
                if prior["status"]!="bounded-open":break
                continue
            if not ready:
                run(sys.executable,MEM/"prepare-membership-ledger.py",REPO,work)
                (work/"forbidden.raw").write_bytes(mask)
                run("c++","-std=c++17","-O2",RUN/"export-conditional-forest.cpp","-o",work/"forest")
                run("c++","-std=c++17","-O2",GEOMETRY/"project-glued-planes.cpp","-o",work/"project")
                run(sys.executable,BANK/"decode-native-59984.py",BANK/"native-59984-physical.json",bank)
                ready=True
            if not physical:
                run(work/"forest",t,cwd=work);run(work/"project",t,cwd=work)
                run(sys.executable,GEOMETRY/"verify-glued-planes.py",work,"complete",t)
                assert digest((work/f"projected-plane-{t}.bin").read_bytes())==expected[t]["full_mask_sha256"]
                assert digest((work/f"projected-new-{t}.bin").read_bytes())==expected[t]["delta_sha256"]
                run(sys.executable,GEOMETRY/"audit-plane-delta.py",work,t)
                physical=True
            output=work/f"selection-{t}.json";args=[sys.executable,HERE/"find-compatible-36.py",work,bank,t,output,cfg["nodes_per_segment"]]
            if prior is not None:
                previous=work/"previous.json";previous.write_text(json.dumps(prior));args.append(previous)
            run(*args)
            q=json.loads(output.read_text());q["segment"]=segment;q["request_source"]=cfg["source_commit"]
            projections=(work/f"geometry-new-signed-{t}.json").read_bytes();projection=json.loads(projections)
            assert projection["sha256_delta"]==expected[t]["delta_sha256"]
            q["new_physical_exteriors"]=projection["new_exteriors"]
            q["independent_full_projection_sha256"]=digest(projections)
            witness={(a,v):line for axes,v,line in projection["effective_families"] for a in axes}
            q["added_geometric_row_witnesses"]=[[a,v,witness[a,v]] for a,v in sorted({(a,v) for _,_,a,v in q["removed_by_gluing"]}) if (a,v) in witness]
            body=(json.dumps(q,separators=(",",":"))+"\n").encode()
            check_saved(body,t,segment,expected[t])
            put(relative,body,f"mo-460505: D41={t} native-host compatibility {q['status']} after {q['nodes_total']} candidate choices")
            print("durable",t,segment,q["status"],flush=True)
            prior=q
            if q["status"]!="bounded-open":break
if __name__=="__main__":main()
