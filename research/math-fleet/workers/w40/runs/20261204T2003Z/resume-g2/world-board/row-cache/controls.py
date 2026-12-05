"""Compare direct, strict cached, and already-materialized clause lists on eight actual original boards."""
from pathlib import Path
import json
import os
import subprocess
import sys
import time
from zipfile import ZipFile

import hosted


def sparse_restore(stage):
    endpoint="repos/tharunekam/math-work/actions/artifacts/15911583596"
    expected="77af345b44daf5dad1da587ed6e9736661d5d8f50a9499dddc95667af4b28c1b"
    meta=json.loads(subprocess.check_output(["gh","api",endpoint]))
    if (meta["digest"]!="sha256:"+expected or meta["size_in_bytes"]!=21772695 or meta["workflow_run"]["id"]!=47472015861
            or meta["workflow_run"]["head_sha"]!="ec0cc9dba8aa52d3eaa8b49969d6c35b17a663f7"):
        raise ValueError("Wrong geometric memoization reference")
    arc=stage/"memo.zip"
    with arc.open("wb") as output:subprocess.run(["gh","api",endpoint+"/zip"],stdout=output,check=True)
    if hosted.h(arc.read_bytes())!=expected:raise ValueError("Incorrect geometric memoization archive")
    with ZipFile(arc) as z:
        files={Path(p).name:p for p in z.namelist()}
        report=json.loads(z.read(files["row-cache-result.json"]))
        if report["rank_count"]!=8779 or len(report["stages"])!=8:raise ValueError("Incomplete measured reference")
        rows=json.loads(z.read(files["row-cache-checks.json"]))
        for r in rows:
            raw=z.read(files[r["name"]+".olean"])
            if r["exit_code"] or r["stderr"] or hosted.h(raw)!=r["olean_sha256"]:raise ValueError(r["name"])
            (stage/(r["name"]+".olean")).write_bytes(raw)
    arc.unlink()


def main():
    stage=Path(sys.argv[1]).resolve();stage.mkdir(parents=True,exist_ok=True)
    lean=str(Path(sys.argv[2]).resolve());env=dict(os.environ,LEAN_PATH=str(stage))
    if subprocess.check_output([lean,"--version"],text=True).strip()!=hosted.VERSION:raise ValueError("Incorrect Lean")
    hosted.restore(stage);sparse_restore(stage)
    checks=[]
    def build(n,src):
        path=stage/(n+".lean");path.write_text(src)
        cmd=[lean,"-j1","-DElab.async=false","-s","131072","-o",n+".olean",n+".lean"]
        t=time.monotonic();p=subprocess.run(cmd,cwd=stage,env=env,text=True,capture_output=True)
        rec={"name":n,"command":cmd,"exit_code":p.returncode,"stdout":p.stdout,"stderr":p.stderr,
             "seconds":round(time.monotonic()-t,3),"source_sha256":hosted.h(path.read_bytes())}
        if p.returncode==0:rec["olean_sha256"]=hosted.h((stage/(n+".olean")).read_bytes())
        checks.append(rec);hosted.dump(stage/"strict-checks.json",checks)
        print(n,rec["seconds"],p.returncode,flush=True)
        if p.returncode or p.stderr or "warning:" in p.stdout or "sorryAx" in p.stdout:
            raise ValueError(n+" failed: "+p.stdout[-2000:]+" "+p.stderr[-800:])
        return rec
    raw="""import MemoBank
namespace W40RowCache
open W40Joint W40PackedBoard
def hot (j : Nat) : List Lit :=
  match bank[j/128]? with
  | none => []
  | some b => (b.data[j%128]?).getD []
def aligned (j : Nat) : Bool :=
  match bank[j/128]? with
  | none => false
  | some b => (b.base+j%128 == j) && decide (j%128 < b.length)
theorem hot_eq_of_alignment (j : Nat) (alignment : aligned j = true) : hot j = read j := by
  cases found : bank[j/128]? with
  | none => simp [aligned,found] at alignment
  | some b =>
    have pair : b.base+j%128 = j ∧ j%128 < b.length := by simpa [aligned,found] using alignment
    unfold hot
    rw [found]
    change (b.data[j%128]?).getD [] = read j
    rw [← b.certified]
    simp [materialize,Array.getElem?_ofFn,pair.2,pair.1]
end W40RowCache
#print axioms W40RowCache.hot_eq_of_alignment
"""
    build("StrictLookup",raw)
    stats=[]
    for i in range(1,9):
        state0="W40DisjointInitial.normalized" if i==1 else f"OriginalStage{i-1}.board.val"
        imp="import DisjointInitial\nimport MemoTape\nimport StrictLookup\n"
        if i>1:imp+=f"import OriginalStage{i-1}\n"
        times={}
        for label,lookup in ([("Fresh","W40Joint.read"),("Hot","W40RowCache.hot")] if i%2 else
                             [("Hot","W40RowCache.hot"),("Fresh","W40Joint.read")]):
            name=f"{label}Control{i}"
            num=f"((W40RiceTape.span {(i-1)*2} 2).map {lookup})"
            body="  refine ⟨?v,?same⟩\n  case same => conv => lhs; reduce\n"
            src=imp+f"namespace {name}\nopen W40PackedBoard\n"+hosted.OPTIONS
            src+=f"def board : {{b : Board // sweep {num} ((1 <<< 17329)-1) {state0} = b}} := by\n"+body+f"end {name}\n"
            times[label]=build(name,src)["seconds"]
            span=f"Rows{label}{i}"
            src=imp+f"namespace {span}\nopen W40PackedBoard\n"+hosted.OPTIONS
            src+=f"def items : {{ls : List (List Lit) // {num} = ls}} := by\n"+body+f"end {span}\n"
            times["prepare_"+label]=build(span,src)["seconds"]
        name=f"Concrete{i}"
        src=imp+f"import RowsHot{i}\nnamespace {name}\nopen W40PackedBoard\n"+hosted.OPTIONS
        src+=f"def board : {{b : Board // sweep RowsHot{i}.items.val ((1 <<< 17329)-1) {state0} = b}} := by\n"+body+f"end {name}\n"
        times["concrete_sweep"]=build(name,src)["seconds"]
        name=f"ControlEqual{i}"
        src="".join(f"import {prefix}{i}\n" for prefix in ["OriginalStage","FreshControl","HotControl","RowsHot","RowsFresh","Concrete"])
        src+=hosted.OPTIONS+f"theorem {name}.all : OriginalStage{i}.board.val = FreshControl{i}.board.val ∧ FreshControl{i}.board.val = HotControl{i}.board.val ∧ HotControl{i}.board.val = Concrete{i}.board.val ∧ RowsFresh{i}.items.val = RowsHot{i}.items.val := ⟨rfl,rfl,rfl,rfl⟩\n#print axioms {name}.all\n"
        equality=build(name,src)
        stats.append({"stage":i,**times,"equality_seconds":equality["seconds"],"equality_object":equality["olean_sha256"]})
        hosted.dump(stage/"strict-stages.json",stats)
    # This proof checks the page metadata only; the geometric clauses were validated by the original table.
    s="import StrictLookup\nnamespace W40RowCache\n"
    s+=hosted.OPTIONS+"theorem every_aligned : (List.range 8779).all aligned = true := by decide +kernel\n"
    s+="theorem hot_eq {j : Nat} (hj : j < 8779) : hot j = W40Joint.read j := hot_eq_of_alignment j (List.all_eq_true.mp every_aligned j (List.mem_range.mpr hj))\nend W40RowCache\n#print axioms W40RowCache.hot_eq\n"
    geometry=build("StrictGeometry",s)
    report={"source":hosted.SOURCE,"geometric_common":hosted.COMMON,"ranks":8779,"visits":1647,"distinct_ranks":1433,
            "stages":stats,"aggregate":{k:round(sum(r[k]for r in stats),3)for k in ["Fresh","Hot","prepare_Fresh","prepare_Hot","concrete_sweep","equality_seconds"]},
            "universal_bounded_geometry":geometry,"revision":os.environ.get("GITHUB_SHA"),"run":os.environ.get("GITHUB_RUN_ID"),"official_single_file":False}
    hosted.dump(stage/"controls.json",report);print("W40_STRICT_TIMINGS "+json.dumps(report,separators=(",",":")),flush=True)


if __name__=="__main__":
    main()
