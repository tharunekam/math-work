"""Join the eight original fixed-core proofs with the complete sparse population census."""
import argparse
import hashlib
import io
import json
import os
from pathlib import Path, PurePosixPath
import shutil
import subprocess
import zipfile

from check_sparse_core_bounds import HERE, SPACE, merge, shared_imports
from accepted_capacities import restore_capacities

def api(path, raw=False):
    result=subprocess.check_output(["gh","api",f"repos/{os.environ['GITHUB_REPOSITORY']}/{path}"])
    return result if raw else json.loads(result)

def archive(run, expected_source, name, job):
    info=api(f"actions/runs/{run}")
    assert info["head_sha"] == expected_source and info["conclusion"] == "success"
    jobs=api(f"actions/runs/{run}/jobs?per_page=100")["jobs"]
    assert [j["conclusion"] for j in jobs if j["name"]==job] == ["success"]
    rows=api(f"actions/runs/{run}/artifacts?per_page=100")["artifacts"]
    matches=[a for a in rows if a["name"]==name and not a["expired"]]
    assert len(matches)==1
    row=matches[0]
    data=api(f"actions/artifacts/{row['id']}/zip",raw=True)
    assert len(data)==row["size_in_bytes"]
    assert "sha256:"+hashlib.sha256(data).hexdigest()==row["digest"]
    return zipfile.ZipFile(io.BytesIO(data)), {k:row[k] for k in ("id","name","size_in_bytes","digest")}

def populate(z,build,prefix,receipt):
    names={}
    for member in z.namelist():
        if member.endswith("/"):
            continue
        name=PurePosixPath(member).name
        if name == receipt or (name.startswith(prefix) and name.endswith((".olean",".lean"))):
            assert name not in names, name
            names[name]=member
    for name,member in names.items():
        if name==receipt:
            continue
        dest=build/name
        if dest.exists():
            if name.endswith(".lean"):
                assert dest.read_bytes()==z.read(member), name
            continue
        dest.write_bytes(z.read(member))
    return json.loads(z.read(names[receipt]))

def run(build,prior,executable,bounds_run,bounds_head,census_run,census_head):
    stock, compiler, _ = shared_imports(build,prior,executable)
    restore_capacities(build,compiler)
    for folder,mod in [("lean","TruthColumns"),("lean","TruthSelections"),("boundary","PackedFree"),
                       ("near45","PackedWindow"),("boundary","SparseCentral")]:
        path=HERE.parent/folder/(mod+".lean")
        dest=build/path.name
        if dest.exists():
            assert dest.read_bytes()==path.read_bytes()
        else:
            shutil.copyfile(path,dest)
    from native_project import configure
    _,_,restore=configure(build,prior,executable)
    restore("SparseCentral")
    metadata=[]
    with_archive,descriptor=archive(census_run,census_head,"sparse-central-catalogue-"+census_head,"check")
    with with_archive as z:
        rec=populate(z,build,"Sparse","sparse-central-catalogue.json")
    assert rec["source"]==census_head and rec["compiler"]==compiler
    assert rec["exit_status"]==0 and rec["physical_words"]==1303
    metadata.append(descriptor)
    first=cases=words=states=0
    for part in range(8):
        name=f"fixed-core-part-{part}-{bounds_head}"
        with_archive,descriptor=archive(bounds_run,bounds_head,name,f"check ({part})")
        with with_archive as z:
            rec=populate(z,build,"Fixed",f"fixed-part-{part}.json")
        assert rec["worker"]==bounds_head and rec["part"]==part and rec["compiler"]==compiler
        assert rec["exit_status"]==0 and rec["first_tail"]==first
        first=rec["stop_tail"]
        cases+=len(rec["proofs"]); words+=rec["physical_words"]
        states+=sum(p["states"] for p in rec["proofs"])
        metadata.append(descriptor)
    assert (first,cases,words,states)==(446,599,1303,1824081)
    groups=[(f"Part{p}.words",f"Part{p}.bound") for p in range(8)]
    pooled,known,lines=merge(groups,"pooled")
    lines += [f"private theorem aligned : SparseCentral.Original.originalWords = {pooled} := by decide +kernel",
        "theorem left_bound {s : Nat → Bool} (free : Free s 90) (size : count s 45 45 = 21)",
        "    (few : count s 45 12 ≤ 3) : count s 0 45 ≤ 19 := by",
        "  have member := SparseCentral.Original.all_right free size few",
        "  rw [aligned] at member",f"  exact {known} s free member",
        "theorem upper {s : Nat → Bool} (free : Free s 90) (size : count s 45 45 = 21)",
        "    (few : count s 45 12 ≤ 3) : count s 0 90 ≤ 40 :=",
        "  whole (left_bound free size few) (Nat.le_of_eq size)"]
    name="FixedSparseComplete"
    header=["import SparseCentralCatalogue"]+[f"import FixedPart{p}" for p in range(8)]+[
        "", "namespace "+SPACE, "open FourTermInterval FourTermInterval.Extrema",
        "set_option maxRecDepth 131072","set_option maxHeartbeats 0",""]
    (build/(name+".lean")).write_text("\n".join(header+lines+["","end "+SPACE,""]),encoding="utf-8",newline="\n")
    stock.kernel(build,name)
    audit=stock.audit(build,"FixedSparseAudit",[(name,SPACE+".left_bound"),(name,SPACE+".upper")])
    receipt=dict(source=os.environ["GITHUB_SHA"],compiler=compiler,inputs=metadata,cores=cases,
        tail_families=first,physical_words=words,states=states,axioms=audit,exit_status=0)
    (build/"fixed-sparse-complete.json").write_text(json.dumps(receipt,indent=2)+"\n")
    print(json.dumps(receipt),flush=True)

if __name__=="__main__":
    parser=argparse.ArgumentParser()
    for field in ("build","prior","executable"):
        parser.add_argument(field,type=lambda s:Path(s).resolve())
    for field in ("bounds","census"):
        parser.add_argument(field+"_run",type=int)
        parser.add_argument(field+"_head")
    run(**vars(parser.parse_args()))
