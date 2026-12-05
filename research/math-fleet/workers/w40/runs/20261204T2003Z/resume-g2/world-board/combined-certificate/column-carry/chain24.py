"""Compare 24 genuine geometric transitions in two complete, single-process Lean runs."""
from io import BytesIO
import json
import lzma
import os
from pathlib import Path
import re
import subprocess
import sys
import time
from zipfile import ZipFile

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parent))
from verify import ARCHIVE_ID, ARCHIVE_SHA, COMMON_OBJECT, ORIGINAL_RUN, ROOT_OBJECT, digest, fetch

stage = Path("stage").resolve()
stage.mkdir()
lean = str(Path(sys.argv[1]).resolve())
candidate = lzma.decompress(next(here.parent.glob("*.lean.xz")).read_bytes())
candidate_sha = "6b0fab7bdc91841539cc22f3f4564be4a537b9fb66824adea6ab962a23373bc7"
assert digest(candidate) == candidate_sha
source = candidate.decode()
version = subprocess.check_output([lean, "--version"],text=True).strip()
assert "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version
meta = json.loads(fetch(""))
assert meta["workflow_run"]["id"] == ORIGINAL_RUN and meta["digest"] == "sha256:"+ARCHIVE_SHA
archive = fetch("/zip")
assert len(archive)==meta["size_in_bytes"] and digest(archive)==ARCHIVE_SHA
with ZipFile(BytesIO(archive)) as z:
    for entry in z.infolist():
        name=Path(entry.filename).name
        if name.endswith(".olean"):
            assert re.fullmatch(r"[A-Za-z0-9_]+\.olean",name)
            target=stage/name
            assert not target.exists()
            target.write_bytes(z.read(entry))
assert digest((stage/"Common.olean").read_bytes())==COMMON_OBJECT
assert digest((stage/"Joined0x1899.olean").read_bytes())==ROOT_OBJECT

root_start=source.index("namespace W40DisjointInitial\n")
marker="end W40DisjointInitial\n"
root_end=source.index(marker,root_start)+len(marker)
seed="import Joined0x1899\n"+source[root_start:root_end]+"#print axioms W40DisjointInitial.good\n"
stage_options="set_option maxRecDepth 100000 in\nset_option maxHeartbeats 100000000 in\n"
b1=source.index(stage_options+"def b1 :=",root_end)
prefix="import DisjointInitial\n"+source[root_end:b1]+"end W40WaveTape\n"
pruned=(here/"PrunedCarry.lean").read_text()
assert digest(pruned.encode())=="73e36d3fb73b5a037bbe0aed5280a8287ffd160ecd6a2df7cde13744244ccfd5"
common=prefix+pruned.removeprefix("import Combined\n")
args=[(int(i),old,int(page),int(length)) for i,old,page,length in
      re.findall(r"def b(\d+) := advance (\w+) (\d+) (\d+) \(by",source)]
assert len(args)==220
assert args[:24]==[(i,"initial" if i==1 else "b"+str(i-1),i-1,1) for i in range(1,25)]
options="set_option maxRecDepth 100000\nset_option maxHeartbeats 100000000\n"
def make_chain(namespace, every):
    out=["import ChainCommon\n",options,f"namespace {namespace}\n","open W40WaveTape W40PackedBoard W40PrunedCarry\n"]
    for i,old,page,length in args[:24]:
        rows=f"((W40RiceTape.span {page} {length}).map W40Joint.read)"
        full=(i%every==0)
        if full:
            kind, action, carry="Board","sweep","W40WaveTape.advance"
        else:
            kind, action, carry="Patch","changes","W40PrunedCarry.carry"
        out.append(f"def p{i} : {{p : {kind} // {action} {rows} mask {old}.val = p}} := by\n")
        out.append("  refine ⟨?v,?e⟩\n  case e => conv => lhs; reduce\n")
        out.append(f"def b{i} := {carry} {old} {page} {length} p{i}\n")
        out.append(f"theorem step{i} : b{i}.val = sweep {rows} mask {old}.val := by\n")
        if full:
            out.append(f"  exact p{i}.property.symm\n")
        else:
            out.append(f"  change unpack {old}.val p{i}.val = _\n")
            out.append(f"  rw [← p{i}.property, replay_changes]\n")
    out.append(f"end {namespace}\n#print axioms {namespace}.b24\n")
    return "".join(out)
def make_equalities():
    out=["import ChainFull\nimport ChainFour\n",options,"namespace ChainEquivalence\nopen W40PackedBoard W40WaveTape\n"]
    out.append("theorem e0 : initial.val = initial.val := rfl\n")
    for i,old,page,length in args[:24]:
        act=f"(fun b => sweep ((W40RiceTape.span {page} {length}).map W40Joint.read) mask b)"
        out.append(f"theorem e{i} : ChainFour.b{i}.val = ChainFull.b{i}.val :=\n")
        out.append(f"  (ChainFour.step{i}).trans ((congrArg {act} e{i-1}).trans (ChainFull.step{i}).symm)\n")
    out.append("end ChainEquivalence\n#print axioms ChainEquivalence.e24\n")
    return "".join(out)

files={"DisjointInitial":seed,"ChainCommon":common,"ChainFull":make_chain("ChainFull",1),
       "ChainFour":make_chain("ChainFour",4),"ChainEquivalence":make_equalities()}
for k,v in files.items():
    (stage/(k+".lean")).write_text(v)

records={}
def compile(name, run=False):
    path=name+".lean"
    cmd=[lean,"-j1","-DElab.async=false","-s","131072"]
    cmd+=["--run",path] if run else ["-o",name+".olean",path]
    t=time.monotonic()
    print("W40_CHAIN_START "+name, flush=True)
    event=subprocess.run(["/usr/bin/time","-o",name+".process","-f","%M %e %U %S"]+cmd,cwd=stage,
            env=dict(os.environ,LEAN_PATH=str(stage)),capture_output=True,text=True)
    elapsed=time.monotonic()-t
    rss,wall,user,system=(stage/(name+".process")).read_text().splitlines()[-1].split()
    obj=stage/(name+".olean")
    rec={"command":cmd,"exit":event.returncode,"elapsed_seconds":round(elapsed,3),
         "process_wall_seconds":float(wall),"peak_rss_kib":int(rss),"user_seconds":float(user),
         "system_seconds":float(system),"source_sha256":digest((stage/path).read_bytes()),
         "object_sha256":digest(obj.read_bytes()) if obj.exists() else None,
         "object_bytes":obj.stat().st_size if obj.exists() else None,"stdout":event.stdout,"stderr":event.stderr}
    records[name]=rec
    (stage/"chain-progress.json").write_text(json.dumps(records,indent=2)+"\n")
    print("W40_CHAIN_CHECK "+json.dumps({name:rec}), flush=True)
    if rec["exit"] or rec["stderr"] or "warning:" in rec["stdout"] or "sorryAx" in rec["stdout"]:
        raise ValueError("Failed "+name)

for n in files:
    compile(n)
assert "ChainEquivalence.e24" in records["ChainEquivalence"]["stdout"]
census="""import ChainEquivalence
open W40WaveTape W40PackedBoard
def main : IO Unit := do
  let visits := (List.range 24).foldl (fun n i => n+(W40RiceTape.span i 1).length) 0
  unless visits == 5760 do throw (IO.userError "wrong number of visits")
  let a := ChainFull.b24.val
  let b := ChainFour.b24.val
  unless a.width == 17329 && b.width == 17329 do throw (IO.userError "wrong seed world count")
  unless (List.range 2080).all (fun k => W40MaskTrie.get a.bits k == W40MaskTrie.get b.bits k) do
    throw (IO.userError "final signed-column disagreement")
  IO.println "5760 original geometric row visits, 24 stage equalities, 2080 signed columns and 17329 seed worlds"
"""
(stage/"ChainCensus.lean").write_text(census)
compile("ChainCensus",True)
result={"candidate_sha256":candidate_sha,"candidate_bytes":len(candidate),"source_stages":len(args),
        "checked_stages":24,"checkpoint_stages":[4,8,12,16,20,24],"source_stage_parameters":args[:24],
        "git_head":os.environ["GITHUB_SHA"],"run_id":int(os.environ["GITHUB_RUN_ID"]),
        "lean_version":version,"imported_balanced_seed":{"run":ORIGINAL_RUN,"artifact":ARCHIVE_ID,"sha256":ARCHIVE_SHA},
        "measurements":records,"scope":"Each timed chain is one fresh Lean process with all 24 declarations retained. Both import the same separately compiled physical seed, tape, and general proof support. All-full runs first; the hybrid runs second on the same runner. Equivalence is checked in an independent third process."}
(stage/"verified-chain.json").write_text(json.dumps(result,indent=2)+"\n")
print("W40_CHAIN_VERIFIED "+json.dumps(result,separators=(",",":")),flush=True)
