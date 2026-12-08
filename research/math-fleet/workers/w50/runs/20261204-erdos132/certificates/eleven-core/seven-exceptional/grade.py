"""Grade the two seven-point source routes without rebuilding unrelated arities."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

workspace, work, receipt = map(lambda value: Path(value).resolve(), sys.argv[1:])
root = Path("research/math-fleet/workers/w50/runs/20261204-erdos132")
own, evidence, peer = [workspace / k / root for k in ("bridge", "evidence", "peer")]
primary, provider = [workspace / k / root for k in ("primary", "provider")]
spec = json.loads((own / "certificates/eleven-core/seven-exceptional/native-sources.json").read_text())
work.mkdir(parents=True, exist_ok=True)
receipt.mkdir(parents=True, exist_ok=True)
proj = workspace / "formal"
def git(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), *args], text=True).strip()
def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
pins = {"evidence":spec["base"], "peer":spec["peer"], "primary":spec["primary"],
        "provider":spec["provider"], "upstream":spec["upstream"], "formal":spec["formal"]}
for directory, value in pins.items():
    assert git(workspace / directory, "rev-parse","HEAD") == value
assert (proj / "lean-toolchain").read_text().strip()==spec["toolchain"]
assert git(proj / ".lake/packages/mathlib", "rev-parse", "HEAD") == spec["mathlib"]
statement = workspace / "upstream/statements/erdos-132.lean"
assert git(workspace / "upstream", "hash-object", str(statement)) == spec["statement_blob"]
sys.path[:0] = [str(primary/"certificates"),str(evidence/"checks")]
from assemble_nine_ten import NAMES, RETAINED_SLOT, restore, slot
from restore_field_shards import api
release = primary / "certificates/nine-ten-checked-release.json"
assert sha(release)=="e9004b9eb6299d1250ffefe9bd3955d204e9702eaee84a1d48868c706a33cf89"
records = {slot(m["name"]):m for m in json.loads(release.read_text())["artifacts"]}
assert set(records) == set(NAMES)
with TemporaryDirectory(dir=work) as tmp:
    locations = [restore(records[n], work/n, Path(tmp)) for n in NAMES if n!=RETAINED_SLOT]
assert len(locations)==12
shared = {}
for folder in locations:
    for f in folder.rglob("*.lean"):
        name = f.relative_to(folder).as_posix()
        digest = sha(f)
        if name in shared and shared[name]!=digest:
            raise RuntimeError("provider source mismatch: "+name)
        shared[name]=digest
source_check = json.loads((primary/"certificates/indexed-six-source-hashes.json").read_text())
assert source_check["patterns"] == 4835 and len(source_check["source_sha256"])==617
assert all(shared.get(name)==d for name,d in source_check["source_sha256"].items())
sources = {}
def add(name,path):
    prev=sources.get(name)
    if prev and sha(prev)!=sha(path):
        raise ValueError("incompatible local sources for "+name)
    sources[name]=path
for directory,key in [(evidence,"original"),(peer,"external")]:
    for module,relative in spec[key].items():
        add(module, directory/relative)
for name in spec["own"]:
    add(name,own/"certificates/integration"/(name+".lean"))
classifier = provider/"certificates/five-colour/four-colour-amalgamation"
complete = api("actions/runs/47775313861")
if complete["conclusion"]=="success":
    from verify_eleven_residuals import load_compact
    locations.insert(0,load_compact(evidence,primary,provider,work,receipt))
    classification="complete-checked-provider"
else:
    generated=work/"original-classification-sources"
    generated.mkdir()
    for script in ("emit_lean.py","emit_geometry.py"):
        subprocess.run([sys.executable,str(classifier/script),str(primary/"certificates/models.tsv"),
                        str(generated)],check=True)
    for f in generated.glob("*.lean"):
        add(f.stem,f)
    for name in ("AmalgamationBatch","AmalgamationGeometry","AmalgamationTransport"):
        add(name,classifier/(name+".lean"))
    add("DenseSixRetained",classifier.parent/"dense-nine/DenseSixRetained.lean")
    classification="original-seven-site-source-dependency-closure"
kernel=work/"local"
kernel.mkdir()
search = [str(Path(p).resolve()) for p in os.environ["LEAN_PATH"].split(os.pathsep) if p]
env=dict(os.environ,LEAN_PATH=os.pathsep.join([str(kernel),*map(str,locations),*search]))
(kernel/"OMAStatements").mkdir()
canonical=kernel/"OMAStatements/S_erdos_132.lean"
shutil.copyfile(statement,canonical)
subprocess.run(["lean","-j1","-o","OMAStatements/S_erdos_132.olean","OMAStatements/S_erdos_132.lean"],
               cwd=kernel,env=env,check=True)
leanver = subprocess.check_output(["lean","--version"],env=env,text=True).strip()
assert "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in leanver
reports,done,active={},set(),set()
def visit(name):
    if name in done: return
    if name in active: raise ValueError("cyclic import "+name)
    src = sources.get(name)
    for location in locations:
        old, obj=location/(name+".lean"),location/(name+".olean")
        if obj.is_file() and old.is_file() and (src is None or sha(src)==sha(old)):
            reports[name]={"source_sha256":sha(old),"prior_checked_object_sha256":sha(obj)}
            done.add(name)
            return
    if src is None:
        if name.split(".")[0] in {"Mathlib","Init","Batteries","Lean","Std","Aesop","Qq","ProofWidgets","FormalConjectures","OMAStatements"}:
            return
        raise FileNotFoundError("missing public import "+name)
    active.add(name)
    for line in src.read_text().splitlines():
        match=re.match(r"^\s*(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?(.+)",line)
        if match:
            for imp in match.group(1).split("--")[0].split(): visit(imp)
    active.remove(name)
    shutil.copyfile(src,kernel/(name+".lean"))
    cmd=["lean","-j1","-s","65536","-o",name+".olean",name+".lean"]
    log=receipt/(name+".log")
    print("+"," ".join(cmd),"source SHA256",sha(src),flush=True)
    with log.open("w") as f:
        p=subprocess.run(cmd,cwd=kernel,env=env,stdout=f,stderr=subprocess.STDOUT)
    print(log.read_text(),end="",flush=True)
    reports[name]={"source_sha256":sha(src),"command":cmd,"exit_status":p.returncode,
                   "stdout_sha256":sha(log)}
    (receipt/"modules.json").write_text(json.dumps(reports,indent=2)+"\n")
    p.check_returncode()
    subprocess.run([sys.executable,str(evidence/"checks/audit_lean_log.py"),str(src),str(log)],check=True)
    done.add(name)
for name in spec["roots"]:
    visit(name)
assert "'Erdos132.ElevenRoot5483Direct.excluded_5483' depends on axioms:" in (receipt/"Eleven5483Direct.log").read_text()
assert "'Erdos132.ElevenRoot5471HexFrame.core_metric' depends on axioms:" in (receipt/"Eleven5471HexFrame.log").read_text()
for name, target in (("Eleven5471Direct","Erdos132.ElevenRoot5471Direct.excluded_5471"),
                     ("ElevenSevenExceptions","Erdos132.ElevenSevenExceptions.both")):
    assert ("'"+target+"' depends on axioms:") in (receipt/(name+".log")).read_text()
(receipt/"grade.json").write_text(json.dumps({"stock_kernel":leanver,"sources":pins,
    "candidate":git(workspace/"bridge","rev-parse","HEAD"),"seven_provider":classification,
    "providers":records,"module_count":len(reports),"targets":spec["roots"],
    "official_statement":spec["statement_blob"]},indent=2)+"\n")
