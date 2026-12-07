"""Restore or finish a source-only original guard using two positive LRAT stages."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from check_original_positive import check, sha
from resume_learned import checkpoint

SOURCE_SHA = "0a9cd64aebf3f41ebac7ea461be333b9904ce6e94e133e7e526144273d3cd729"
CADICAL_COMMIT = "f13d74439a5b5c963ac5b02d05ce93a8098018b8"

def original():
    rows=[]
    for m,sign in [(2,-1),(16,1)]:
        for d in range(1,277//m+1):
            for a in range(278-m*d):
                rows.append([sign*(a+t*d+1) for t in range(m+1)])
    rows.extend([[-(279-2*d),-(279-d)] for d in range(1,140)])
    rows.extend([[-278],[-277],list(range(262,277))])
    data=("p cnf 278 21602\n"+"".join(" ".join(map(str,c))+" 0\n" for c in rows)).encode()
    if hashlib.sha256(data).hexdigest()!=SOURCE_SHA:raise ValueError("wrong physical original")
    return data

def run_logs(args,path):
    with path.open("w") as f:
        p=subprocess.run([str(v) for v in args],stdout=f,stderr=subprocess.STDOUT)
    if p.returncode not in [0,20]:raise RuntimeError(f"failed {args[0]} with {p.returncode}")
    return p.returncode

def run(engine,cadical,work,manifest,key,export):
    spec=json.loads(manifest.read_bytes())[key]
    case=work/key;case.mkdir(parents=True,exist_ok=True);export.mkdir(parents=True,exist_ok=True)
    seed=spec["signed_guard"];unit=case/"original-plus-guard.cnf";source=case/"original.cnf"
    data=original();source.write_bytes(data);nr=21602+len(seed)
    unit.write_bytes(f"p cnf 278 {nr}\n".encode()+data.split(b"\n",1)[1]+b"".join(f"{x} 0\n".encode() for x in seed))
    for stem in ["stitch_conditional","lift_original"]:
        subprocess.run(["c++","-std=c++17","-O2","-Wall","-Wextra","-pedantic",str(engine/(stem+".cpp")),"-o",str(case/stem)],check=True)
    first=case/"first.lrat";second=case/"second.lrat";warm=case/"resumed.cnf";rinfo=case/"restart.json"
    initial=run_logs([cadical,"--lrat","--no-binary","-c",str(spec["first_cap"]),unit,first],case/"first.log")
    state={"case":key,"guard":seed,"producer_commit":CADICAL_COMMIT,"producer_binary_sha256":sha(cadical),
        "original_sha256":sha(source),"guarded_source_sha256":sha(unit),"first_returned":initial,
        "first_lrat_sha256":sha(first),"first_budget":spec["first_cap"]}
    if initial==20:
        accumulated=first
    else:
        checkpoint(unit,first,warm,rinfo,5500)
        done=run_logs([cadical,"--lrat","--no-binary","-c",str(spec["second_cap"]),warm,second],case/"second.log")
        state.update(second_returned=done,second_budget=spec["second_cap"],restart=json.loads(rinfo.read_bytes()),second_lrat_sha256=sha(second))
        if done!=20:
            state["complete"]=False
            (case/"outcome.json").write_text(json.dumps(state,indent=2)+"\n")
            shutil.copyfile(case/"outcome.json",export/(key+".json"))
            print("CAPPED",key,flush=True);return
        selected=case/"selected.ids";selected.write_text(" ".join(map(str,state["restart"]["selected_prior_lrat_ids"]))+"\n")
        accumulated=case/"conditional-slice.lrat"
        run_logs([case/"stitch_conditional",nr,first,selected,second,accumulated],case/"stitch.log")
        state["stitch"]=(case/"stitch.log").read_text().strip()
    lifted=case/"original-positive.lrat";catalog=case/"all-implied.cnf";truth=case/"independent.json"
    run_logs([case/"lift_original",source,accumulated,lifted,catalog,0,*seed],case/"lift.log")
    check(source,lifted,truth)
    cert=json.loads(truth.read_bytes())
    row=cert["final_derived_clause"]
    if not set(row)<=set(-x for x in seed):raise ValueError("final original is not a consequence excluding this whole signed guard")
    if spec.get("expected_global_sha256") and cert["proof_sha256"]!=spec["expected_global_sha256"]:
        raise ValueError("deterministic earlier global proof was not reproduced")
    dest=export/(key+".lrat.gz");tmp=export/(key+".lrat.gz.tmp")
    with tmp.open("wb") as f:subprocess.run(["gzip","-3","-n","-c",str(lifted)],stdout=f,check=True)
    tmp.replace(dest)
    state.update(complete=True,original_only=cert,lift=(case/"lift.log").read_text().strip(),compressed_sha256=sha(dest),compressed_bytes=dest.stat().st_size)
    (case/"outcome.json").write_text(json.dumps(state,indent=2)+"\n")
    shutil.copyfile(case/"outcome.json",export/(key+".json"))
    print("ORIGINAL_SOURCE_EXCLUSION",key,cert["positive_additions"],cert["strictly_checked_positive_hints"],row,cert["proof_sha256"],state["compressed_sha256"],flush=True)

if __name__=="__main__":
    a=argparse.ArgumentParser()
    for name in ("engine","cadical","work","manifest","export"):a.add_argument(name,type=Path)
    a.add_argument("key")
    v=a.parse_args();run(v.engine.resolve(),v.cadical.resolve(),v.work.resolve(),v.manifest.resolve(),v.key,v.export.resolve())
