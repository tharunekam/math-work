"""Kernel-grade the canonical eleven-site equality from the leaf, Hall and four-colour reductions."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

workspace, work, receipt = map(lambda value: Path(value).resolve(), sys.argv[1:])
root = Path("research/math-fleet/workers/w50/runs/20261204-erdos132")
own, evidence, peer = [workspace / k / root for k in ("bridge", "evidence", "peer")]
primary, provider = [workspace / k / root for k in ("primary", "provider")]
integration = own / "certificates/integration"
catalogue = own / "certificates/eleven-core"
manifests = [json.loads((catalogue/name).read_text()) for name in (
    "seven-exceptional/native-sources.json", "eight-root-word-sources.json", "nine-root-join-sources.json")]
spec = manifests[0]
work.mkdir(parents=True, exist_ok=True)
receipt.mkdir(parents=True, exist_ok=True)
proj = workspace / "formal"
def git(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), *args], text=True).strip()
def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
pins = {"evidence":"69ef22a0fd36494ad8d2926ff01fa0ad5aa8d86c", "peer":spec["peer"], "primary":spec["primary"],
        "provider":spec["provider"], "upstream":spec["upstream"], "formal":spec["formal"]}
for directory, value in pins.items():
    assert git(workspace / directory, "rev-parse","HEAD") == value
assert (proj / "lean-toolchain").read_text().strip()==spec["toolchain"]
assert git(proj / ".lake/packages/mathlib", "rev-parse", "HEAD") == spec["mathlib"]
statement = workspace / "upstream/statements/erdos-132.lean"
assert git(workspace / "upstream", "hash-object", str(statement)) == spec["statement_blob"]
sys.path[:0] = [str(primary/"certificates"),str(evidence/"checks")]
from assemble_nine_ten import main as assemble
from restore_field_shards import api
release = evidence / "certificates/nine-ten-checked-release.json"
assert sha(release) == "e9004b9eb6299d1250ffefe9bd3955d204e9702eaee84a1d48868c706a33cf89"
locations = assemble(release,work/"nine-ten",evidence)
records = json.loads(release.read_text())["artifacts"]
sources = {}
def add(name,path):
    prev = sources.get(name)
    if prev and sha(prev) != sha(path):
        raise ValueError("incompatible local sources for " + name)
    sources[name] = path
for manifest in manifests:
    for directory,key in [(evidence,"original"),(peer,"external")]:
        for module,relative in manifest[key].items():
            add(module,directory/relative)
    for name in manifest["own"]:
        add(name,integration/(name+".lean"))
new = ["ElevenSixLeaf","ElevenSixHall","ElevenSixMatching","ElevenSixAllWords","ElevenMatchingAssembly"]
for name in new:
    add(name,integration/(name+".lean"))
from collections import defaultdict
fallback = defaultdict(list)
for path in evidence.rglob("*.lean"):
    if "verification" not in path.relative_to(evidence).parts:
        fallback[path.stem].append(path)
upstream = "f4d47a3d6b2669d176ee3e05ba47c4559a953984"
provider_dir = work / "fishburn-provider"
provider_dir.mkdir()
original = provider_dir / "upstream.lean"
published = provider_dir / "ConvexRigidityPublished.lean"
endpoint = f"repos/lefttosolve2/open-math-agents/contents/proofs/erdos-132.R1.H1.R1.H3.lean?ref={upstream}"
with original.open("wb") as destination:
    subprocess.run(["gh", "api", "-H", "Accept: application/vnd.github.raw+json", endpoint], stdout=destination, check=True)
subprocess.run([sys.executable, str(evidence / "certificates/near-convex/prepare_provider.py"),
                str(original), str(published)], check=True)
if hashlib.sha256(published.read_bytes()).hexdigest() != "19fed62a92383e535b6237c97ab66aa61ca126197523f29d0040f150317c7c72":
    raise ValueError("canonical Fishburn provider mismatch")
add("ConvexRigidityPublished", published)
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
    classification="original-amalgamation-source-dependency-closure"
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
    if src is None and name in fallback:
        candidates=fallback[name]
        if len({sha(p) for p in candidates}) != 1:
            raise ValueError("ambiguous original sources: " + str(candidates))
        src=candidates[0]
    for location in ([] if name in new else locations):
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
visit("ElevenMatchingAssembly")
for name in new:
    log = (receipt/(name+".log")).read_text()
    wanted = re.findall(r"^#print axioms (\S+)",sources[name].read_text(),re.M)
    actual = re.findall(r"^'([^']+)' (?:depends on axioms:|does not depend on any axioms)",log,re.M)
    if not wanted or len(actual) != len(wanted) or set(wanted) != set(actual) or "warning:" in log:
        raise ValueError("incomplete native axiom audit: "+name)
    shutil.copyfile(sources[name],receipt/(name+".lean"))
if not any("Erdos132.ElevenMatchingAssembly.minimum" in line for line in actual):
    raise ValueError("missing final equality audit")
(receipt/"grade.json").write_text(json.dumps({"stock_kernel":leanver,"sources":pins,
    "candidate":git(workspace/"bridge","rev-parse","HEAD"),"seven_provider":classification,
    "small_case_providers":records,"modules_checked_or_restored":len(reports),"targets":new,
    "official_statement":spec["statement_blob"],"upstream_fishburn_commit":upstream},indent=2)+"\n")
