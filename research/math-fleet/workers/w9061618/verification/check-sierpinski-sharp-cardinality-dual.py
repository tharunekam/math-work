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
result = runner / "result" / "sharp-cardinality-dual"
stage = runner / "sharp-cardinality-dual"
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
library = run([lake,"env",sys.executable,"-I","-c","import os;print(os.environ['LEAN_PATH'])"],formal,"path").stdout.decode().strip()
env["LEAN_PATH"] = os.pathsep.join([str(stage)]+[str((formal/entry).resolve()) for entry in library.split(os.pathsep) if entry])
from concurrent.futures import ThreadPoolExecutor

folder = "research/math-fleet/workers/w9061618/publication/sierpinski-finite-1e17/optimal-width-dual/"
prefix = "SierpinskiSharpCardinalityDual"
core = prefix+"Core"
data = prefix+"Data"
groups = [prefix+"Group"+str(i).zfill(2) for i in range(10)]
names = [data, core, *groups, prefix]
expected = {data: ["block_gives_width"], core: ["bounded_sound","width_sound","lower_from_checks","total"],
            prefix: ["full_lower","registered_lower"]}
summary = {}
for name in names:
    source = git("show", "HEAD:"+folder+name+".lean")
    (stage/(name+".lean")).write_bytes(source)
    summary[name] = {"source_sha256":hashlib.sha256(source).hexdigest()}

def compile_module(name):
    checked = run([lean, "-j1", "-DElab.async=false", "-DwarningAsError=true",
                   "--json", "-o", name+".olean", name+".lean"], stage, name, check=False)
    row = summary[name]
    row["exit"] = checked.returncode
    audits = []
    for raw_line in checked.stdout.splitlines():
        if raw_line.strip():
            line = json.loads(raw_line).get("data", "")
            if "depends on axioms" in line or "does not depend on any axioms" in line:
                audits.append(line)
    row["audits"] = audits
    row["accepted"] = checked.returncode == 0 and b"sorryAx" not in checked.stdout + checked.stderr
    for suffix in expected.get(name, []):
        result_lines = [line for line in audits if prefix+"."+suffix+"'" in line]
        if len(result_lines) != 1:
            row["accepted"] = False
            continue
        line = result_lines[0]
        deps = re.search(r"depends on axioms: \[(.*?)\]", line)
        if "does not depend on any axioms" not in line and not (deps and set(deps[1].split(", ")) <= {"propext","Classical.choice","Quot.sound"}):
            row["accepted"] = False
    return row["accepted"]

if compile_module(data):
    with ThreadPoolExecutor(max_workers=2) as pool:
        compiled = list(pool.map(compile_module, [core]+groups))
    if all(compiled):
        compile_module(prefix)
invalid = [name for name in names if not summary[name].get("accepted")]
(result/"modules.json").write_text(json.dumps({"source_commit":rev, "modules":summary, "failed_or_dependent":invalid}, indent=2)+"\n")
if invalid:
    raise SystemExit("Failed or dependent modules: "+", ".join(invalid))
