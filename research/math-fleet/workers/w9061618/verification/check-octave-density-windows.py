"""Compile each original module after its imports and save the exact native output."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

runner = Path.cwd()
formal = runner / "formal"
repo = runner / "harness"
result = runner / "result" / "sidon"
stage = runner / "sidon"
result.mkdir(parents=True, exist_ok=True)
stage.mkdir(exist_ok=True)
native = Path(os.environ["GRAPH_LEAN_BIN"])
lean = native / "lean.exe"
lake = native / "lake.exe"
env = dict(os.environ,PATH=str(native)+os.pathsep+os.environ["PATH"])
def run(args, cwd, stem, *, check=True):
    args = [str(x) for x in args]
    done = subprocess.run(args,cwd=cwd,env=env,capture_output=True)
    (result / (stem+".command")).write_text(subprocess.list2cmdline(args)+"\n")
    (result / (stem+".stdout")).write_bytes(done.stdout)
    (result / (stem+".stderr")).write_bytes(done.stderr)
    (result / (stem+".exit")).write_text(str(done.returncode)+"\n")
    print(stem, done.returncode, flush=True)
    if done.returncode or stem not in ("formal","path"):
        sys.stdout.buffer.write(done.stdout + done.stderr)
        sys.stdout.buffer.flush()
    if check:
        done.check_returncode()
    return done

def git(*args):
    return subprocess.check_output(["git","-C",str(repo),*args])

rev = git("rev-parse","HEAD").decode().strip()
(result/"commit.txt").write_text(rev+"\n")
version = run([lean,"--version"],stage,"kernel").stdout
assert b"819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version
group = run([lake,"build","FormalConjecturesForMathlib.Combinatorics.Basic"],formal,"formal",check=False)
library = run([lake,"env",sys.executable,"-I","-c","import os;print(os.environ['LEAN_PATH'])"],formal,"path").stdout.decode().strip()
env["LEAN_PATH"] = os.pathsep.join([str(stage)]+[str((formal/entry).resolve()) for entry in library.split(os.pathsep) if entry])
invalid = set() if group.returncode == 0 else {"FormalConjecturesForMathlib.Combinatorics.Basic"}
theorems = {"RetainedPrimeCount":["retained","after_deletion"],"OneWidthDeletion":["collision_exponent","deletion_jump","owner_separation","supply_room"],"OctaveVolume":["pressure_window"],"OctaveLabelGeometry":["square_separation","word_injective"],"OctavePrimeHeight":["label_supply","valid","separates_labels"],"OctaveDeletion":["erased_mem","erased_budget","erased_geometric","erased_gap96","erased_two_height","erasedFrom_mem","prime_window_erased_mem","prime_window_row_budget","prime_window_height_comparison","prime_window_erased_weighted"],"OctaveSidonSet":["sidonSet_sidon","sidonSet_infinite","logarithmic_stage_count"],"OctaveDensity":["octave_stage","octave_quantitative_sidon"]}
summary = {}
for module in "E39WeightedDeletion E39SparseCharges E39GapDeletion MixedRadixSidon SparseHeightTags MixedRadixRigidity ModulusBlocks PrimeCodeSidon CodeCounting PrimeHeight DyadicPrimeSupply PrimeDigits DyadicPrimeCount RetainedPrimeCount CollisionWitness CollisionList AlterationCount E39PrimeWitnesses CollisionCoordinates SurvivingWords DeletionSeparation DeletionTables CompleteDeletionBound CoordinatesBounds CriticalSidonBudget CriticalSidonHeight LogCriticalBudget BinaryHeightMaximum BinaryHeightCost BinaryHeightPair BinaryHeightCoordinates OctaveVolume OneWidthDeletion OctaveLabelGeometry OctavePrimeHeight OctaveDeletion OctaveSidonSet OctaveDensity".split():
    name = module + ".lean"
    source = git("show","HEAD:research/math-fleet/workers/w9061618/research/"+name)
    (stage/name).write_bytes(source)
    imports = set(re.findall(r"^import ([^\s]+)",source.decode(),re.M))
    meta = {"source_sha256":hashlib.sha256(source).hexdigest()}
    summary[module] = meta
    if imports & invalid:
        invalid.add(module)
        meta["blocked_imports"] = sorted(imports & invalid)
        print(module,"requires",meta["blocked_imports"],flush=True)
        continue
    done = run([lean,"-j2","-DElab.async=false","-DwarningAsError=true","--json","-o",module+".olean",name],stage,module,check=False)
    meta["kernel_exit"] = done.returncode
    if done.returncode or b"sorryAx" in done.stdout+done.stderr:
        invalid.add(module)
        continue
    audits = []
    for line in done.stdout.splitlines():
        if not line.strip(): continue
        value = json.loads(line).get("data","")
        if "depends on axioms" in value or "does not depend on any axioms" in value:
            audits.append(value)
    meta["audited_declarations"] = audits
    for name in theorems.get(module,[]):
        namespace = {"RetainedPrimeCount":"PrimeCount","OneWidthDeletion":"OneWidth"}.get(module,"OctaveVolume")
        matched = [x for x in audits if namespace+"."+name+"'" in x]
        if len(matched)!=1:
            invalid.add(module)
            continue
        ds = re.search(r"depends on axioms: \[(.*?)\]",matched[0])
        if "does not depend on any axioms" not in matched[0] and not (ds and set(ds[1].split(", ")) <= {"propext","Quot.sound","Classical.choice"}):
            invalid.add(module)
(result/"modules.json").write_text(json.dumps({"source_commit":rev,"modules":summary,"failed_or_dependent":sorted(invalid)},indent=2))
if invalid:
    raise SystemExit("Failed or dependent modules: "+", ".join(sorted(invalid)))
