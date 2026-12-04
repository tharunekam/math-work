"""Verify W40 hosted artifact digests and replay provenance; stage geometric modules for linking."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import sys
import tempfile
from zipfile import ZipFile

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"rup"))
from compile_leaf import generate

RAW="47438239299"
GEOMETRY="47439512078"
PIN="819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
AXIOMS="[propext, Classical.choice, Quot.sound]"


def digest(data):return hashlib.sha256(data).hexdigest()


def validate_file(path,data):
    if path.exists():
        if digest(path.read_bytes()) != digest(data):raise ValueError("Staged object changed: "+str(path))
    else:
        tmp=path.with_suffix(path.suffix+".tmp")
        tmp.write_bytes(data)
        tmp.replace(path)


def inspect(run,job,art,zpath,shard,tree,build,receipts,expected,geom_hashes):
    blob=digest(zpath.read_bytes())
    assert art["digest"]=="sha256:"+blob
    assert art["size_in_bytes"]==zpath.stat().st_size
    assert art["workflow_run"]["id"]==int(run)
    geom=run==GEOMETRY
    rows=[]
    with ZipFile(zpath) as z:
        if geom:
            base=json.loads(z.read("receipts/base.json"))
            assert base["exit_code"]==0 and PIN in base["lean_version"]
            for ext,key in [("lean","source_sha256"),("olean","olean_sha256")]:
                name="W40SemanticBase."+ext;data=z.read("build/"+name)
                assert digest(data)==base[key]
                validate_file(build/name,data)
            if not (receipts/"base.json").exists():(receipts/"base.json").write_text(json.dumps(base,indent=2)+"\n")
        else:
            assert PIN in z.read("lean-version.txt").decode()
        names=[f for f in z.namelist() if re.fullmatch(r"receipts/n\d+\.json",f)]
        assert len(names)==len(set(names)) and {Path(x).stem for x in names}==set(expected)
        for name in sorted(names):
            data=z.read(name);row=json.loads(data);n=row["node"]
            assert PIN in row["lean_version"] and row["exit_code"]==0 and row["stderr"]==""
            assert Path(name).stem==n and row["canonical_case"]==json_nodes[n]["canonical_case"]
            audited="W40LeafSemantic."+n if geom else "W40Leaf.unsat"
            assert row["stdout"].strip()==f"'{audited}' depends on axioms: {AXIOMS}"
            for key,suffix in [("cnf_sha256","-core.cnf"),("lrat_sha256","-core.lrat")]:
                assert row[key]==digest((tree/(n+suffix)).read_bytes())
            if geom:
                assert row["base_olean_sha256"]==base["olean_sha256"]
                assert row["mapping_sha256"]==digest((tree/(n+"-core-mapping.json")).read_bytes())
                assert row["generated_sha256"]==geom_hashes[n]
                for ext,key in [("lean","generated_sha256"),("olean","olean_sha256")]:
                    filename="W40Leaf"+n+"."+ext;b=z.read("build/"+filename)
                    assert digest(b)==row[key];validate_file(build/filename,b)
            else:
                with tempfile.TemporaryDirectory() as scratch:
                    source=Path(scratch)/"Leaf.lean"
                    num=generate(tree/(n+"-core.cnf"),tree/(n+"-core.lrat"),source)
                    assert num==(row["input_clauses"],row["learned_clauses"])
                    assert digest(source.read_bytes())==row["generated_sha256"]
            validate_file(receipts/(n+".json"),data)
            rows.append({"node":n,"case":row["canonical_case"],"source_sha256":row["generated_sha256"],
                         "receipt_sha256":digest(data),**({"olean_sha256":row["olean_sha256"]} if geom else {})})
    return {"repository":"tharunekam/math-work","run":int(run),"commit":art["workflow_run"]["head_sha"],
            "job":job["id"],"job_url":f'https://github.com/tharunekam/math-work/actions/runs/{run}/job/{job["id"]}',
            "shard":shard,"artifact_id":art["id"],"artifact_name":art["name"],"bytes":art["size_in_bytes"],
            "sha256":blob,"leaf_count":len(rows),"leaves":rows}


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    for arg in ["snapshot","zips","tree","build","indices"]:parser.add_argument(arg,type=Path)
    a=parser.parse_args();a.build.mkdir(parents=True,exist_ok=True);a.indices.mkdir(parents=True,exist_ok=True)
    ds=json.loads(a.snapshot.read_bytes())
    json_nodes=json.loads((a.tree/"TREE.json").read_bytes())["nodes"]
    leaves=[n for n,v in json_nodes.items() if v["status"]=="solved"]
    assert len(leaves)==150
    geom_order=sorted(leaves,key=lambda n:(-(a.tree/(n+"-core.lrat")).stat().st_size,n))
    lookup={r["node"]:r["sha256"] for r in json.loads((HERE.parent/"rup/semantic-source-manifest.json").read_bytes())["rows"]}
    for run,d in ds.items():
        jobs={j["name"]:j for j in d["jobs"]}
        geom=run==GEOMETRY
        for art in d["artifacts"]:
            if not re.search(r"-\d+$",art["name"]):continue
            shard=int(art["name"].rsplit("-",1)[1])
            if shard>=12:continue
            index=a.indices/(str(art["id"])+".json")
            if index.is_file():continue
            zp=a.zips/(str(art["id"])+".zip")
            if not zp.exists():continue
            job=jobs[("geometry" if geom else "refute")+f" ({shard})"]
            assert job["conclusion"]=="success"
            dest=a.build/("receipts" if geom else "raw-receipts");dest.mkdir(exist_ok=True)
            wanted=geom_order[shard::12]
            out=inspect(run,job,art,zp,shard,a.tree,a.build,dest,wanted,lookup)
            index.write_text(json.dumps(out,indent=2)+"\n")
            print(run,shard,out["leaf_count"],flush=True)
