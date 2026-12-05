"""Materialize each of 8,779 geometric clauses once; compare whole kernel-checked stages."""
from hashlib import sha256
import json
import lzma
import os
from pathlib import Path
import shutil
import subprocess
import sys
import time
from zipfile import ZipFile


HERE = Path(__file__).resolve().parent
WORLD = HERE.parent
COMMON = "469d40db1ed31d59649f618d7fe88f20d43f19f80476901027274d9e06cff5df"
SOURCE = "6db3ea72e7c23ba2cc27c8c5fb75df26300a54f15cb49826a419147b9a11f4da"
SEED = "58ba22f86b2be97afc0704573f621696a38e6c8bea82e1825be277a055f0f399"
OLD_ARCHIVE = "b219eef8e541e3ce68731283cb2e275f835088845d028c551c6b3fec7c45d9f0"
VERSION = "Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)"
OPTIONS = "set_option maxRecDepth 100000 in\nset_option maxHeartbeats 100000000 in\n"


def h(raw):
    return sha256(raw).hexdigest()


def dump(p,json_data):
    p.write_text(json.dumps(json_data,indent=2)+"\n")


def restore(stage):
    endpoint="repos/tharunekam/math-work/actions/artifacts/15911138037"
    metadata=json.loads(subprocess.check_output(["gh","api",endpoint]))
    if (metadata["workflow_run"]["id"]!=47470385112 or metadata["size_in_bytes"]!=31202281
            or metadata["digest"]!="sha256:"+OLD_ARCHIVE or metadata["workflow_run"]["head_sha"]!="2971724735eaa94510a22d4886cd7e37c9a8fb2c"):
        raise ValueError("Unrecognized balanced seed archive")
    archive=stage/"seed.zip"
    with archive.open("wb") as stream:
        subprocess.run(["gh","api",endpoint+"/zip"],stdout=stream,check=True)
    if h(archive.read_bytes())!=OLD_ARCHIVE:
        raise ValueError("Seed archive checksum differs")
    with ZipFile(archive) as z:
        files={Path(x).name:x for x in z.namelist()}
        items=json.loads(z.read(files["progress.json"]))["results"]
        if len(items)!=123 or items[-1]["module"]!="DisjointInitial" or items[-1]["olean_sha256"]!=SEED:
            raise ValueError("Incomplete balanced proof inventory")
        for name,pin in [("Common.olean",COMMON)]+[(r["module"]+".olean",r["olean_sha256"])for r in items]:
            raw=z.read(files[name])
            if h(raw)!=pin:
                raise ValueError("Changed seed component "+name)
            (stage/name).write_bytes(raw)
    archive.unlink()


def main():
    stage=Path(sys.argv[1]).resolve()
    stage.mkdir(parents=True,exist_ok=True)
    lean=str(Path(sys.argv[2]).resolve())
    if subprocess.check_output([lean,"--version"],text=True).strip()!=VERSION:
        raise ValueError("Wrong Lean")
    restore(stage)
    expanded=lzma.decompress(next((WORLD/"retimed-global").glob("*.lean.xz")).read_bytes())
    if len(expanded)!=402827 or h(expanded)!=SOURCE:
        raise ValueError("Wrong retimed source")
    full=expanded.decode()
    start=full.index("namespace W40RiceTape\n")
    end=full.index("end W40RiceTape",start)+len("end W40RiceTape")
    tape="import Common\n"+full[start:end]+"\n"
    env=dict(os.environ,LEAN_PATH=str(stage))
    results=[]
    def build(name,source):
        path=stage/(name+".lean")
        path.write_text(source)
        cmd=[lean,"-j1","-DElab.async=false","-s","131072","-o",name+".olean",path.name]
        before=time.monotonic()
        run=subprocess.run(cmd,cwd=stage,env=env,capture_output=True,text=True)
        rec={"name":name,"seconds":round(time.monotonic()-before,3),"command":cmd,"exit_code":run.returncode,
             "stdout":run.stdout,"stderr":run.stderr,"source_sha256":h(path.read_bytes())}
        if run.returncode==0:
            obj=stage/(name+".olean")
            rec.update(olean_sha256=h(obj.read_bytes()),olean_bytes=obj.stat().st_size)
        results.append(rec)
        dump(stage/"row-cache-checks.json",results)
        print(name,rec["seconds"],run.returncode,flush=True)
        if run.returncode or run.stderr or "warning:" in run.stdout or "sorryAx" in run.stdout:
            raise ValueError(f"{name}: {run.stdout[-1800:]} {run.stderr[-1000:]}")
        return rec
    build("MemoGeometry",(HERE/"MemoGeometry.lean").read_text())
    build("MemoTape",tape)
    pages=list(range(0,8779,128))
    batches=[]
    for group in range(0,len(pages),4):
        name="MemoPages"+str(group//4);batches.append(name)
        lines=["import MemoGeometry","namespace W40RowCache","open W40PackedBoard W40Joint"]
        for i in pages[group:group+4]:
            lines.append(OPTIONS+f"def b{i} : Block := makeBlock {i} {min(128,8779-i)} (by\n"
                         "  refine ⟨?v, ?e⟩\n  case e => conv => lhs; reduce)")
        lines.append("end W40RowCache")
        build(name,"\n".join(lines)+"\n")
    imports="".join("import "+n+"\n" for n in batches)
    bank=imports+"namespace W40RowCache\nopen W40Joint W40PackedBoard\n"
    bank+="def bank : Array Block := #["+ ",".join("b"+str(i)for i in pages)+"]\n"
    bank+="""def cached (j : Nat) : List Lit :=
  match bank[j/128]? with
  | some b => lookup b j
  | none => read j
theorem cached_eq (j : Nat) : cached j = read j := by
  cases found : bank[j/128]? with
  | none => simp [cached,found]
  | some b => simp [cached,found,lookup_eq]
end W40RowCache
#print axioms W40RowCache.cached_eq
"""
    build("MemoBank",bank)
    summary=[]
    for index in range(1,9):
        sources={}
        for mode in ["Original","Memoized"]:
            name=f"{mode}Stage{index}"
            prev=f"{mode}Stage{index-1}.board.val" if index>1 else "W40DisjointInitial.normalized"
            inputs=["MemoTape","DisjointInitial"]
            if mode=="Memoized":inputs.append("MemoBank")
            if index>1:inputs.append(f"{mode}Stage{index-1}")
            lookup="W40Joint.read" if mode=="Original" else "W40RowCache.cached"
            src="".join("import "+n+"\n"for n in inputs)+f"namespace {name}\nopen W40PackedBoard\n"
            src+=OPTIONS+f"def board : {{b : Board // sweep ((W40RiceTape.span {(index-1)*2} 2).map {lookup}) ((1 <<< 17329)-1) {prev} = b}} := by\n"
            src+="  refine ⟨?v,?same⟩\n  case same => conv => lhs; reduce\n"
            src+=f"end {name}\n#print axioms {name}.board\n"
            sources[mode]=(name,src)
        order=["Original","Memoized"] if index%2 else ["Memoized","Original"]
        samples={m:build(*sources[m]) for m in order}
        both=f"import OriginalStage{index}\nimport MemoizedStage{index}\n"
        both+=OPTIONS+f"theorem MemoStageEquality.s{index} : OriginalStage{index}.board.val = MemoizedStage{index}.board.val := by rfl\n#print axioms MemoStageEquality.s{index}\n"
        equality=build("MemoEquality"+str(index),both)
        summary.append({"stage":index,"start_page":(index-1)*2,"page_count":2,"original":samples["Original"]["seconds"],
                        "memoized":samples["Memoized"]["seconds"],"equality":equality["seconds"],"equality_olean":equality["olean_sha256"]})
        dump(stage/"bounded-stages.json",summary)
    sample_source="import MemoTape\ndef main : IO Unit := do\n"
    sample_source+='  for j in List.range 8 do\n    IO.println (toString (W40RiceTape.span (j*2) 2))\n'
    (stage/"VisitCounts.lean").write_text(sample_source)
    r=subprocess.run([lean,"--run","VisitCounts.lean"],cwd=stage,env=env,capture_output=True,text=True)
    if r.returncode or r.stderr:raise ValueError("Cannot count original source visits: "+r.stdout+r.stderr)
    visits=[json.loads(x) for x in r.stdout.strip().splitlines()]
    if len(visits)!=8 or any(i<0 or i>=8779 for v in visits for i in v):raise ValueError("Unexpected original ranks")
    for row,ranks in zip(summary,visits):row["visits"]=len(ranks)
    pre=sum(x["seconds"] for x in results if x["name"].startswith("MemoPages") or x["name"]=="MemoBank")
    report={"lean_version":VERSION,"original_geometric_common_olean":COMMON,"original_source":SOURCE,"rank_count":8779,
            "materialized_pages":len(pages),"cache_seconds":round(pre,3),"full_retimed_visits":52664,"stages":summary,
            "bounded_visits":sum(map(len,visits)),"bounded_distinct_ranks":len({i for v in visits for i in v}),
            "bounded_original_seconds":round(sum(v["original"] for v in summary),3),
            "bounded_memoized_seconds":round(sum(v["memoized"] for v in summary),3),
            "universal_lookup":next(x for x in results if x["name"]=="MemoBank"),
            "run_id":os.environ.get("GITHUB_RUN_ID"),"revision":os.environ.get("GITHUB_SHA"),"official_single_file":False}
    dump(stage/"row-cache-result.json",report)
    print("W40_ROW_TIMINGS "+json.dumps(report,separators=(",",":")),flush=True)


if __name__=="__main__":
    main()
