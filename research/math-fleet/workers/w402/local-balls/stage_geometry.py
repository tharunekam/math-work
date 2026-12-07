"""Reproduce the original finite refutations and join them to the physical ball proof."""
import base64
import hashlib
import io
import json
from pathlib import Path
import shutil
import sys
import zipfile

worker = Path(__file__).resolve().parents[1]
stage = Path(sys.argv[1]).resolve()
sat = worker / "local-balls/sat"
sys.path.insert(0, str(sat))
from ball_cnf import check_proof, model
from emit_lean import generate

def digest(raw):
    return hashlib.sha256(raw).hexdigest()

manifest = json.loads((worker / "local-balls/geometry-inputs.json").read_bytes())
conclusion = manifest.pop("BallDistance")
for name, row in [*manifest.items(), ("BallDistance", conclusion)]:
    data = (worker / row["path"]).read_bytes()
    if digest(data) != row["sha256"]:
        raise ValueError("source differs for " + name)
    path = stage / row["path"]
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(data)

generated = stage / "local-balls/generated"
generated.mkdir(parents=True, exist_ok=True)
archive = base64.b64decode((sat / "ball-unsat.zip.b64").read_bytes())
expected = json.loads((sat / "verified-traces.json").read_bytes())
if digest(archive) != expected["sha256"] or len(archive) != expected["size"]:
    raise ValueError("original SAT archive differs")
modules = []
with zipfile.ZipFile(io.BytesIO(archive)) as verified:
    if verified.testzip() is not None:
        raise ValueError("invalid original SAT archive")
    for name, tag, triangle in [("Open", "open", False), ("Triangle", "triangle", True)]:
        bound = expected["files"][tag]
        raw = verified.read(tag + ".lrat")
        core = verified.read(tag + "-core.json")
        cnf = verified.read(tag + ".cnf")
        if [digest(b) for b in [raw,core,cnf]] != [bound["lrat_sha256"],bound["core_sha256"],bound["cnf_sha256"]]:
            raise ValueError("individual original differs for " + tag)
        _, clauses = model(triangle)
        steps, _ = check_proof(list(clauses), raw.decode("utf-8"))
        if len(steps) != bound["inferences_checked"]:
            raise ValueError("refutation length differs for " + tag)
        modules.extend(generate(json.loads(core), generated, name))
shutil.copyfile(sat / "TenSlotGraph.lean", generated / "TenSlotGraph.lean")
modules.append("TenSlotGraph")
for name in modules:
    path = generated / (name + ".lean")
    data = path.read_bytes()
    lines = data.decode("utf-8").splitlines()
    manifest[name] = {
        "path": path.relative_to(stage).as_posix(), "sha256": digest(data),
        "imports": [line.split()[1] for line in lines if line.startswith("import ")],
        "exports": [line.split()[2] for line in lines if line.startswith("#print axioms ")],
    }
manifest["BallDistance"] = conclusion
(stage / "local-balls/kernel-inputs.json").write_text(json.dumps(manifest,indent=2) + "\n")
shutil.copyfile(worker / "local-balls/verify_modules.py", stage / "local-balls/verify_modules.py")
