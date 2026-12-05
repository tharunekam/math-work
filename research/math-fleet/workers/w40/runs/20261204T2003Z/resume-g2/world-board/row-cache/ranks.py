"""Separate the original Rice span decoder from rank-to-clause cost on exact geometric stage states."""
from pathlib import Path
import json
import os
import subprocess
import sys
import time
from zipfile import ZipFile
import controls
import hosted


def restore_strict(stage):
    api="repos/tharunekam/math-work/actions/artifacts/15913011297"
    sha="4f74bc00d7149c189fbd8c36507b72d416b5015d2aa2ba2ca577f19ce81351fa"
    meta=json.loads(subprocess.check_output(["gh","api",api]))
    if (meta["workflow_run"]["id"]!=47472904038 or meta["workflow_run"]["head_sha"]!="6fb5d25c81f8ca7533e0e49905d7817800b4413a"
            or meta["size_in_bytes"]!=93218 or meta["digest"]!="sha256:"+sha):raise ValueError("Wrong strict lookup archive")
    arc=stage/"strict.zip"
    with arc.open("wb")as f:subprocess.run(["gh","api",api+"/zip"],stdout=f,check=True)
    if hosted.h(arc.read_bytes())!=sha:raise ValueError("Incorrect strict result")
    with ZipFile(arc)as z:
        files={Path(p).name:p for p in z.namelist()}
        receipts={r["name"]:r for r in json.loads(z.read(files["strict-checks.json"]))}
        for n in ["StrictLookup","StrictGeometry"]:
            r=receipts[n];raw=z.read(files[n+".olean"])
            if r["exit_code"] or r["stderr"] or hosted.h(raw)!=r["olean_sha256"]:raise ValueError(n)
            (stage/(n+".olean")).write_bytes(raw)
        previous=json.loads(z.read(files["controls.json"]))
    arc.unlink()
    return previous


def main():
    d=Path(sys.argv[1]).resolve();d.mkdir(parents=True,exist_ok=True)
    lean=str(Path(sys.argv[2]).resolve());env=dict(os.environ,LEAN_PATH=str(d))
    if subprocess.check_output([lean,"--version"],text=True).strip()!=hosted.VERSION:raise ValueError("Wrong compiler")
    hosted.restore(d);controls.sparse_restore(d);previous=restore_strict(d)
    checks=[]
    def check(n,source):
        p=d/(n+".lean");p.write_text(source)
        cmd=[lean,"-j1","-DElab.async=false","-s","131072","-o",n+".olean",n+".lean"]
        t=time.monotonic();v=subprocess.run(cmd,cwd=d,env=env,capture_output=True,text=True)
        r={"module":n,"command":cmd,"seconds":round(time.monotonic()-t,3),"exit_code":v.returncode,"stdout":v.stdout,
           "stderr":v.stderr,"source_sha256":hosted.h(p.read_bytes())}
        if v.returncode==0:r["olean_sha256"]=hosted.h((d/(n+".olean")).read_bytes())
        checks.append(r);hosted.dump(d/"rank-profile-checks.json",checks);print(n,r["seconds"],r["exit_code"],flush=True)
        if v.returncode or v.stderr or "warning:" in v.stdout or "sorryAx" in v.stdout:
            raise ValueError(n+" failed: "+v.stdout[-1400:]+v.stderr[-600:])
        return r
    body="  refine ⟨?v,?e⟩\n  case e => conv => lhs; reduce\n"
    all_stats=[]
    for i in range(1,9):
        stage=(i-1)*2
        initial="W40DisjointInitial.normalized" if i==1 else f"OriginalStage{i-1}.board.val"
        rank=f"Ranks{i}";base="import DisjointInitial\nimport MemoTape\nimport StrictGeometry\n"
        if i>1:base+=f"import OriginalStage{i-1}\n"
        src=base+f"namespace {rank}\n"+hosted.OPTIONS+f"def values : {{xs : List Nat // W40RiceTape.span {stage} 2 = xs}} := by\n"+body+f"end {rank}\n"
        out={"stage":i,"rice_span":check(rank,src)["seconds"]}
        imp=base+f"import {rank}\n"
        for name,op in ([("Base","W40Joint.read"),("Cache","W40RowCache.hot")]if i%2 else
                        [("Cache","W40RowCache.hot"),("Base","W40Joint.read")]):
            m=f"Rank{name}Items{i}"
            src=imp+f"namespace {m}\nopen W40PackedBoard\n"+hosted.OPTIONS
            src+=f"def items : {{ls : List (List Lit) // {rank}.values.val.map {op} = ls}} := by\n"+body+f"end {m}\n"
            out["map_"+name]=check(m,src)["seconds"]
            n=f"Rank{name}Board{i}"
            src=imp+f"namespace {n}\nopen W40PackedBoard\n"+hosted.OPTIONS
            src+=f"def board : {{b : Board // sweep ({rank}.values.val.map {op}) ((1 <<< 17329)-1) {initial} = b}} := by\n"+body+f"end {n}\n"
            out["sweep_from_ids_"+name]=check(n,src)["seconds"]
        n=f"RankConcrete{i}"
        src=imp+f"import RankBaseItems{i}\nnamespace {n}\nopen W40PackedBoard\n"+hosted.OPTIONS
        src+=f"def board : {{b : Board // sweep RankBaseItems{i}.items.val ((1 <<< 17329)-1) {initial} = b}} := by\n"+body+f"end {n}\n"
        out["literal_only"]=check(n,src)["seconds"]
        n=f"RankEquality{i}"
        src="".join(f"import {m}{i}\n" for m in ["OriginalStage","RankBaseItems","RankCacheItems","RankBaseBoard","RankCacheBoard","RankConcrete"])
        src+=hosted.OPTIONS+f"theorem {n}.all : RankBaseItems{i}.items.val = RankCacheItems{i}.items.val ∧ OriginalStage{i}.board.val = RankBaseBoard{i}.board.val ∧ RankBaseBoard{i}.board.val = RankCacheBoard{i}.board.val ∧ RankCacheBoard{i}.board.val = RankConcrete{i}.board.val := ⟨rfl,rfl,rfl,rfl⟩\n#print axioms {n}.all\n"
        e=check(n,src);out.update(equality_seconds=e["seconds"],equality_sha256=e["olean_sha256"])
        all_stats.append(out);hosted.dump(d/"rank-profile-stages.json",all_stats)
    sums={k:round(sum(v[k]for v in all_stats),3) for k in ["rice_span","map_Base","map_Cache","sweep_from_ids_Base","sweep_from_ids_Cache","literal_only","equality_seconds"]}
    report={"run":os.environ.get("GITHUB_RUN_ID"),"revision":os.environ.get("GITHUB_SHA"),"lean_version":hosted.VERSION,
            "source":hosted.SOURCE,"original_geometric_object":hosted.COMMON,"worlds":17329,"original_board_heads":8,
            "ranks_visited":1647,"distinct_ranks":1433,"aggregate":sums,"stages":all_stats,
            "previous_direct_span_plus_map_plus_sweep":previous["aggregate"]["Fresh"],"official_single_file":False}
    hosted.dump(d/"rank-profile.json",report)
    print("W40_RANK_PROFILE "+json.dumps(report,separators=(",",":")),flush=True)
if __name__=="__main__":main()
