"""Check the elementary interval bounds, then bind them to the original accepted slope-19 bytes."""
import hashlib
import json
import os
import shutil
import subprocess
from pathlib import Path

root = Path(os.environ["GITHUB_WORKSPACE"])
formal = root / "formal"
work = root / "work"
canonical = root / "canonical"
results = root / "results"
results.mkdir(exist_ok=True)
worker = Path("research/math-fleet/workers/w854")
src = work / worker / "rank/original-cover"
build = formal / ".lake/build/lib/lean"
results.mkdir(exist_ok=True)
receipt = {"mathlib":os.environ["MATHPIN"],"formal":os.environ["FCPIN"],"modules":{}}

def digest(data):
    return hashlib.sha256(data).hexdigest()

def blob(data):
    return hashlib.sha1(b"blob "+str(len(data)).encode()+b"\x00"+data).hexdigest()

def compile_source(name, data, expected):
    rel=Path(*name.split(".")).with_suffix(".lean")
    lean=formal/rel
    lean.parent.mkdir(parents=True,exist_ok=True)
    lean.write_bytes(data)
    obj=build/rel.with_suffix(".olean")
    obj.parent.mkdir(parents=True,exist_ok=True)
    cmd=["lake","env","lean","-j","2","-DautoImplicit=true","-DrelaxedAutoImplicit=true","-o",str(obj),rel.as_posix()]
    log=results/(name+".log")
    with log.open("wb") as out:
        proc=subprocess.run(cmd,cwd=formal,stdout=out,stderr=subprocess.STDOUT,timeout=2300)
    row={"source_blob":blob(data),"source_sha256":digest(data),"exit":proc.returncode,"theorems":expected}
    receipt["modules"][name]=row
    (results/"kernel.json").write_text(json.dumps(receipt,indent=2)+"\n",encoding="utf-8")
    print(name,proc.returncode,row["source_sha256"],flush=True)
    if proc.returncode:
        print(log.read_text(encoding="utf-8",errors="replace")[-11000:])
        raise RuntimeError(name+" failed")
    text=" ".join(log.read_text(encoding="utf-8",errors="replace").split())
    for theorem in expected:
        assert "'"+theorem+"' depends on axioms:" in text or "'"+theorem+"' does not depend on any axioms" in text,theorem
    assert obj.is_file()
    row["object_sha256"]=digest(obj.read_bytes())
    (results/"kernel.json").write_text(json.dumps(receipt,indent=2)+"\n",encoding="utf-8")

def pinned(file, expected):
    data=file.read_bytes()
    assert blob(data)==expected,(file,blob(data),expected)
    return data

def extract(s,start,end):
    a,b=s.index(start),s.index(end)
    assert a<b
    return s[a:b]

problems=[]
def attempt(name,data,expected):
    try:
        compile_source(name,data,expected)
        return True
    except (RuntimeError, AssertionError, subprocess.TimeoutExpired) as error:
        problems.append(name+": "+str(error))
        return False

bounded=attempt("W854IntervalBudget",(src/"W854IntervalBudget.lean").read_bytes(), ["W854.OriginalCover.interval_rank_budget","W854.OriginalCover.propagate_fifteen"])
budget_path=bounded and attempt("W854PrimeIntervalTravel",(src/"W854PrimeIntervalTravel.lean").read_bytes(), ["W854.OriginalCover.capFrom_sound","W854.OriginalCover.pad_zero"])
# This first module needs only Mathlib. It uses literal declarations from the
# working sources and reports every analytically independent theorem before donor setup.
base=(src/"W854OriginalCover.lean").read_text(encoding="utf-8")
arena=(src/"W854DyadicCover.lean").read_text(encoding="utf-8")
weighted=(src/"W854WeightedRanks.lean").read_text(encoding="utf-8")
core=("import Mathlib.NumberTheory.Chebyshev\nimport Mathlib.Tactic\nopen scoped BigOperators\n"
      "namespace W854.OriginalCover\n"+extract(base,"def argument", "def admissible")+
      extract(arena,"theorem dyadic_lower", "def BlockGoal")+
      weighted.split("namespace W854.OriginalCover\n",1)[1]+
      "\n#print axioms W854.OriginalCover.high_eighteen\n")
(results/"W854WeightedRanks.lean").write_text(core,encoding="utf-8")
direct_dyadic=("import Mathlib.NumberTheory.Chebyshev\nimport Mathlib.Tactic\nnamespace W854.DirectDyadic\n"+
    extract(base,"def argument","def admissible")+extract(arena,"theorem dyadic_lower","def BlockGoal")+
    "\nend W854.DirectDyadic\n#print axioms W854.DirectDyadic.high_eighteen\n")
direct_high=attempt("W854DirectDyadic",direct_dyadic.encode(),["W854.DirectDyadic.high_eighteen"])
weighted_ok=attempt("W854WeightedRanks",core.encode(),["W854.OriginalCover."+s for s in
    ["high_eighteen","weighted_upper","power_upper","lower_twelve"]])
# The exact original formal and Mathlib pins are the same ones used in the
# authenticated 3-file stock run. Its canonical and private reductions remain separate.
lakefile=formal/"lakefile.toml"
with lakefile.open("a",encoding="utf-8") as stream:
    stream.write('\n[[lean_lib]]\nname = "OMAReductions"\nglobs = ["OMAReductions.+"]\n'
                 'leanOptions = { autoImplicit = true, relaxedAutoImplicit = true }\n')
fcmod="FormalConjectures.OEIS.«247824»"
subprocess.run(["lake","build",fcmod],cwd=formal,check=True,timeout=2100)
target="OeisA247824.conjecture_2"
directions=[(target+".R1",canonical,None),(target+".R2",canonical,None),
  (target+".R2.H2.R1",canonical,"3587af24ceed961c4b95d19f214bbf089f3fa1bb"),
  (target+".R2.H2.R1.H1.R2",work/worker/"rank/slope-pairs","ac1d08fd85aae888c3d94b7dd2608802e407f0dc"),
  (target+".R2.H2.R1.H1.R2.H2.R1",work/worker/"rank/two-slope-split","ad177fe44bb65f33c3fc66429a32f2ed7a9cdef7")]
for stem,repo,sha in directions:
    rel="reductions/"+stem+".lean"
    if sha is None: sha=subprocess.check_output(["git","-C",str(repo),"rev-parse","HEAD:"+rel],text=True).strip()
    compile_source("OMAReductions.R_"+stem.replace(".","_"),pinned(repo/rel,sha),[])
spec=json.loads((src/"analytical-scope.json").read_text(encoding="utf-8"))
donor=work/worker/"rank/two-slope-split/proofs"/(directions[-1][0]+".H1.lean")
data=pinned(donor,spec["slope19_git_blob"])
for row in spec["stock_rank_declarations"]:
    local=row["theorem"].rsplit(".",1)[-1]
    header=f"theorem {local} : Nat.primeCounting' {row['strict_argument']} = {row['rank']} :="
    assert ("\n"+header) in data.decode(),header
compile_source("W854CheckedSlope19",data,[])
if budget_path:
    attempt("W854FifteenTrajectory",(src/"W854FifteenTrajectory.lean").read_bytes(), ["W854.OriginalCover.backward_fifteen_at_850"])
if bounded:
    uniform=attempt("W854FifteenUniform",(src/"W854FifteenUniform.lean").read_bytes(), ["W854.OriginalCover.global_fifteen","W854.OriginalCover.original_lower_fifteen"])
    if uniform and direct_high:
        attempt("W854DirectRange",(src/"W854DirectRange.lean").read_bytes(), ["W854.DirectDyadic.original_of_16_through_46"])
if weighted_ok and attempt("W854LowerThirteen",(src/"W854LowerThirteen.lean").read_bytes(),
        ["W854.OriginalCover.slope_thirteen","W854.OriginalCover.lower_thirteen"]):
    if attempt("W854MiddleRange",(src/"W854MiddleRange.lean").read_bytes(), ["W854.OriginalCover.original_of_14_through_46"]):
        attempt("W854FourteenAdapter",(src/"W854FourteenAdapter.lean").read_bytes(), ["W854.OriginalCover.slope_fourteen","W854.OriginalCover.original_of_15_through_46"])
# Preserve this expensive donor .olean and its source with the original pins so a
# small adapter correction can compare and reuse the verified native inputs.
for name in ("W854CheckedSlope19","W854IntervalBudget","W854PrimeIntervalTravel","W854WeightedRanks","W854LowerThirteen","W854MiddleRange"):
    if receipt["modules"].get(name,{}).get("exit")==0:
        shutil.copy2(build/(name+".olean"),results/(name+".olean"))
if problems:
    raise RuntimeError("; ".join(problems))
