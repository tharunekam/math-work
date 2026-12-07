"""Check the 82-rank consequence from two digest-pinned native Lean runs."""
from hashlib import sha1, sha256
import json
import os
from pathlib import Path, PurePosixPath
import shutil
import subprocess
import sys
import zipfile

import check_inputs as checker

here = Path(__file__).resolve().parent
root = checker.ROOT
output = checker.OUT
receipt = checker.RESULTS
receipt.mkdir(exist_ok=True, parents=True)
repo = "repos/tharunekam/math-work"
prepared = len(sys.argv) == 3
if len(sys.argv) not in (1, 3):
    raise ValueError("Pass both prepared artifact directories, or use native-inputs.json")


def api(path):
    return json.loads(subprocess.check_output(["gh", "api", repo + path]))


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def locate(root, tail):
    files = [p for p in root.rglob(Path(tail).name)
             if p.is_file() and p.as_posix().endswith("/" + tail)]
    if len(files) != 1:
        raise ValueError(f"Expected one copy of {tail} in {root}, found {len(files)}")
    return files[0]


def recover(key, workflow, prefix):
    src = pins[key]
    run = api(f"/actions/runs/{src['run_id']}")
    art = api(f"/actions/artifacts/{src['artifact_id']}")
    if (run["conclusion"] != "success" or run["status"] != "completed"
        or run["head_branch"] != "research/math-fleet/w844"
        or run["head_sha"] != src["commit"] or run["run_attempt"] != src["attempt"]
        or run["path"] != ".github/workflows/" + workflow
        or art["workflow_run"]["id"] != run["id"] or art["expired"]
        or art["name"] != f"{prefix}-{run['id']}-{src['attempt']}"
        or art["digest"] != src["digest"]):
        raise ValueError("Native input provenance mismatch: " + key)
    archive = root / (key + ".zip")
    with archive.open("wb") as stream:
        subprocess.run(["gh","api",repo + f"/actions/artifacts/{art['id']}/zip"],
                       check=True, stdout=stream)
    if "sha256:" + digest(archive) != src["digest"]:
        raise ValueError("Transfer digest mismatch: " + key)
    dest = root / key
    dest.mkdir()
    with zipfile.ZipFile(archive) as z:
        for item in z.infolist():
            path = PurePosixPath(item.filename)
            if path.is_absolute() or ".." in path.parts or ":" in item.filename or "\\" in item.filename:
                raise ValueError("Unexpected archive path")
        z.extractall(dest)
    archive.unlink()
    if "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" not in locate(dest,"lean-version.txt").read_text(encoding="utf-8-sig"):
        raise ValueError("Lean compiler mismatch")
    if locate(dest,"mathlib.sha").read_text().strip() != checker.SPEC["mathlib"]:
        raise ValueError("Mathlib mismatch")
    return dest


def registered_source(path, blob):
    data = path.read_bytes()
    if sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest() != blob:
        raise ValueError("The registered source changed: " + str(path))
    return sha256(data).hexdigest()


if prepared:
    five, outer = [Path(value).resolve() for value in sys.argv[1:]]
    manifest = json.loads((here.parent / "all-five/native-inputs.json").read_bytes())
    staged = json.loads((root / "results/staged.json").read_bytes())
    if staged["exit"] != 0 or staged["artifacts"] != manifest["artifacts"]:
        raise ValueError("Prepared artifacts do not match the authenticated stage")
    outer_inputs = [entry for entry in staged["artifacts"] if entry["directory"] == "outer"]
    if len(outer_inputs) != 1:
        raise ValueError("Expected the original outer-input artifact")
    pins = {
        "five": {"run_id": int(os.environ["GITHUB_RUN_ID"]),
                 "commit": os.environ["GITHUB_SHA"],
                 "source_blob": manifest["final_source_blob"],
                 "compiled_in_current_job": True},
        "outer": outer_inputs[0],
        "original_artifacts": staged["artifacts"],
    }
    for directory in (five, outer):
        version = locate(directory, "lean-version.txt").read_text(encoding="utf-8-sig")
        if "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" not in version:
            raise ValueError("Prepared compiler mismatch")
        if locate(directory, "mathlib.sha").read_text().strip() != checker.SPEC["mathlib"]:
            raise ValueError("Prepared Mathlib mismatch")
else:
    pins = json.loads((here / "native-inputs.json").read_bytes())
    five = recover("five", "w844-all-five-join.yml", "w844-five-ranks")
    outer = recover("outer", "w844-outer-82-inputs.yml", "w844-outer-82-inputs")
whole = json.loads(locate(five, "all-five/whole-kernel.json").read_bytes())
inv_file = locate(five, "all-five/object-sha256.json")
inventory = json.loads(inv_file.read_bytes())
exact = registered_source(here.parent / "all-five/AllEndpoints.lean",
                          pins["five"]["source_blob"])
if (whole["exit"] != 0 or whole["source_sha256"] != exact
    or inventory["W844AllEndpoints.olean"] != whole["olean_sha256"]):
    raise ValueError("Five-endpoint theorem receipt mismatch")
leaf_names = [row["module"] for row in checker.SPEC["leaves"]] + ["W844ResidualInputBridge"]
# Build Formal Conjectures and source-backed dependencies in this clean checkout.
lib = checker.FORMAL / "OMAReductions"
lib.mkdir(exist_ok=True)
config = checker.FORMAL / "lakefile.toml"
if 'name = "OMAReductions"' not in config.read_text(encoding="utf-8"):
    with config.open("a", encoding="utf-8") as stream:
        stream.write('\n[[lean_lib]]\nname = "OMAReductions"\nglobs = ["OMAReductions.+"]\n'
                     'leanOptions = { autoImplicit = true, relaxedAutoImplicit = true }\n')
parents = []
for row in checker.SPEC["reductions"]:
    name = "R_" + Path(row["path"]).stem.replace(".", "_")
    (lib / (name + ".lean")).write_bytes(checker.pinned(row))
    parents.append(name)
checker.run("SourceBackedParents", ["lake","build","OMAReductions."+parents[-1]],
            [output/"OMAReductions"/(n+".olean") for n in parents])

five_objects = inv_file.parent / "objects"
for rel, expected in inventory.items():
    path = PurePosixPath(rel)
    if path.is_absolute() or ".." in path.parts or ":" in rel or "\\" in rel or path.suffix != ".olean":
        raise ValueError("Unexpected module path: " + rel)
    source = five_objects / rel
    if digest(source) != expected:
        raise ValueError("Object digest mismatch: " + rel)
    target = output / rel
    target.parent.mkdir(parents=True,exist_ok=True)
    shutil.copy2(source,target)
shared = json.loads(locate(outer, "outer-82/RegisteredParents.json").read_bytes())
required = {"OMAReductions/R_"+Path(r["path"]).stem.replace(".","_")+".olean"
            for r in checker.SPEC["reductions"]}
if shared["exit"] != 0 or {k.replace("\\","/") for k in shared["objects"]} != required:
    raise ValueError("Missing registered parent")
for row in checker.SPEC["reductions"]:
    checker.pinned(row)
differences = [rel for key, value in shared["objects"].items()
               if inventory[rel := key.replace("\\","/")] != value]
if differences:
    # Independent Lean workers can serialize the same sources differently.
    # Re-elaborate the original four leaves directly against the restored parents.
    for row in checker.SPEC["leaves"]:
        name = row["module"]
        lines = checker.pinned(row).decode("utf-8").splitlines(keepends=True)
        split = max(i for i,s in enumerate(lines) if s.startswith("import ")) + 1
        body = "".join(lines[split:])
        if body.count("theorem OMA.solution :") != 1 or "_root_." in body:
            raise ValueError("Unexpected registered export")
        source = "".join(lines[:split]) + "\nnamespace " + name + "\n" + body.replace(
            "theorem OMA.solution :", "theorem result :", 1) + "\nend " + name + "\n#print axioms " + name + ".result\n"
        checker.compile_module(name, source.encode(), [name+".result"])
    checker.compile_module("W844ResidualInputBridge", (here/"InputBridge.lean").read_bytes(),
                           ["W844AllResidualRanks.of_last_five"])
else:
    for name in leaf_names:
        info = json.loads(locate(outer,"outer-82/"+name+".json").read_bytes())
        obj = locate(outer, "lib/lean/"+name+".olean")
        symbol = name+".result" if name != "W844ResidualInputBridge" else "W844AllResidualRanks.of_last_five"
        if (info["exit"] != 0 or info["objects"] != {name+".olean":digest(obj)}
            or symbol not in info["axioms"] or set(info["axioms"][symbol])-checker.ALLOWED):
            raise ValueError("Missing checked canonical input: "+name)
        shutil.copy2(obj,output)
(receipt / "provenance.json").write_text(json.dumps({
    "native":pins,"five_source_sha256":exact,"objects_from_five":len(inventory),
    "outer_leaves":leaf_names,"recompiled_shared_reductions_mismatch":differences},indent=2)+"\n")
checker.compile_module("W844AllResidualRanks", (here/"AllResidualRanks.lean").read_bytes(),
                       ["W844AllResidualRanks.registered",
                        "W844AllResidualRanks.conjecture_of_rank_and_trajectories"])

if prepared:
    archive = inv_file.parent / "objects"
    for name in [*leaf_names, "W844AllResidualRanks"]:
        original = output / (name + ".olean")
        target = archive / (name + ".olean")
        shutil.copy2(original, target)
        inventory[name + ".olean"] = digest(target)
    inv_file.write_text(json.dumps(inventory, indent=2) + "\n", encoding="utf-8")
    (receipt / "complete-object-sha256.json").write_text(
        json.dumps(inventory, indent=2) + "\n", encoding="utf-8")
