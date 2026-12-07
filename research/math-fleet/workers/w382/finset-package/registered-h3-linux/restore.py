"""Import the accepted Windows H3 certificate and recheck its aggregate with pinned Linux Lean."""
from hashlib import sha256
from io import BytesIO
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from zipfile import ZipFile

REPOSITORY = "tharunekam/math-work"
PRODUCER = "922c7e82745ff2a7959c7a40b758ab6438bed3fd"
PRIOR = "ea256c557a19175ef7970286c71faa34f7479641"
RECOVERY = "5e8686849271c59f14a67ee72b024ed223967b63"
KERNEL = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
WINDOWS = f"Lean (version 4.33.1, x86_64-w64-windows-gnu, commit {KERNEL}, Release)"
LINUX = f"Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit {KERNEL}, Release)"
OUTER_SHA = "b9a026d257f5aed31385661f2a5c9ea620e9c97144fc3cfdf2575d13f8523383"
INNER_SHA = "74b02c39ab9e2727b45a4e2a91d2b8fc4fd3d2f599372faa38fc3f812af6d76e"
UPPER_SHA = "2578482c5234e4899275a647f53f845659eaa47dd3246b9393137cc7f074d047"
UPPER = "DensePhysical23Upper"
NAMESPACE = "Erdos142Interval90.DensePopulation.P23."
THEOREM = NAMESPACE + "upperRecovered"

def digest(data):
    return sha256(data).hexdigest()

def api(endpoint):
    return subprocess.check_output(["gh", "api", f"repos/{REPOSITORY}/{endpoint}"])

def checked_zip(raw, size, expected):
    if len(raw) != size or digest(raw) != expected:
        raise ValueError("archive length or SHA-256 mismatch")
    archive = ZipFile(BytesIO(raw))
    names = archive.namelist()
    if len(set(names)) != len(names) or archive.testzip() is not None:
        raise ValueError("corrupt or duplicate archive members")
    return archive

def head(path):
    return subprocess.check_output(["git", "-C", path, "rev-parse", "HEAD"], text=True).strip()

build, worker, prior, executable = map(lambda arg: Path(arg).resolve(), sys.argv[1:])
assert os.environ["GITHUB_REPOSITORY"] == REPOSITORY
assert os.environ["GITHUB_REF"] == "refs/heads/research/math-fleet/w382"
assert head(worker) == PRODUCER and head(prior) == PRIOR
build.mkdir(parents=True, exist_ok=True)
sys.path[:0] = [str(worker / "boundary"), str(worker / "census")]
from accepted_capacities import restore_capacities
from native_project import configure
from rank20_kernel import restore_twenty

stock, version, compile_closure = configure(build, prior, executable)
assert version == LINUX
meta = json.loads(api("actions/artifacts/16047070439"))
assert meta["id"] == 16047070439 and not meta["expired"]
assert meta["workflow_run"]["id"] == 47761764971 and meta["workflow_run"]["head_sha"] == RECOVERY
assert meta["size_in_bytes"] == 16462028 and meta["digest"] == "sha256:" + OUTER_SHA
outer_raw = api("actions/artifacts/16047070439/zip")
with checked_zip(outer_raw, 16462028, OUTER_SHA) as outer:
    original_receipt = outer.read("dense23-upper-receipt.json")
    receipt = json.loads(original_receipt)
    assert receipt["compiler"] == WINDOWS and receipt["source_commit"] == RECOVERY
    assert int(receipt["run_id"]) == 47761764971 and receipt["exit_status"] == 0
    assert receipt["original_producer"] == PRODUCER and receipt["original_artifact"] == 16032628314
    assert receipt["original_archive_sha256"] == INNER_SHA and receipt["theorem"] == THEOREM
    assert receipt["source_sha256"] == UPPER_SHA and len(receipt["axioms"]) == 259
    assert all(set(deps) <= stock.ALLOWED for deps in receipt["axioms"].values())
    accepted_object = "9d71bf1302647579d064df0a7dd4bf181d28d8cd7468883caa6cf933f36eee47"
    assert receipt["object_sha256"] == accepted_object
    assert digest(outer.read(UPPER + ".olean")) == accepted_object
    aggregate = outer.read(UPPER + ".lean")
    assert digest(aggregate) == UPPER_SHA
    nested = outer.read("original-dense23.zip")
    modules = ["DensePhysical23Data"] + [f"DensePhysical23Page{n:03d}" for n in range(128)]
    assert set(receipt["original_objects"]) == set(modules)
    with checked_zip(nested, 16676274, INNER_SHA) as inner:
        source_population = inner.read("DensePopulation.lean")
        for name in modules:
            record = receipt["original_objects"][name]
            for ext, key in [(".lean", "source_sha256"), (".olean", "object_sha256")]:
                data = inner.read(name + ext)
                assert digest(data) == record[key] and len(data) > 0, name + ext
                (build / (name + ext)).write_bytes(data)

# The frozen oracle readers authenticate their original Windows compiler and sources.
# The closure below is rebuilt with the separately authenticated Linux executable.
restore_capacities(build, WINDOWS)
folders = [worker / part for part in ("boundary", "census", "lean", "forest", "unit",
                                      "extrema", "affine", "joins", "halves")]
staged = set()
def stage(name):
    if name == "Std" or name in stock.BASE or name in staged:
        return
    staged.add(name)
    source = next(folder / (name + ".lean") for folder in folders
                  if (folder / (name + ".lean")).is_file())
    dest = build / source.name
    if dest.exists():
        assert dest.read_bytes() == source.read_bytes(), name
    else:
        shutil.copyfile(source, dest)
    for dependency in stock.imports(source):
        stage(dependency)

stage("DensePopulation")
assert (build / "DensePopulation.lean").read_bytes() == source_population
compile_closure("DensePopulation")
restore_twenty(build, WINDOWS)
(build / (UPPER + ".lean")).write_bytes(aggregate)
command = [str(executable), "-DwarningAsError=true", "-j1", "-M4096",
           "-o", UPPER + ".olean", UPPER + ".lean"]
environment = dict(os.environ, LEAN_PATH=str(build))
output = Path(os.environ["W382_RECEIPTS"])
output.mkdir(parents=True, exist_ok=True)
with (output / "linux-aggregate.log").open("wb") as log:
    subprocess.run(command, cwd=build, env=environment, stdout=log, stderr=subprocess.STDOUT,
                   check=True, timeout=3600)
assert (build / (UPPER + ".olean")).stat().st_size > 64
axioms = stock.audit(build, "AuditLinuxRegisteredH3Dependency", [(UPPER, THEOREM)])
assert axioms[THEOREM] == receipt["axioms"][THEOREM]
(build / "dense23-upper-receipt.json").write_bytes(original_receipt)
replay = {"source_commit": os.environ["GITHUB_SHA"], "run": os.environ["GITHUB_RUN_ID"],
          "input_archive": meta["id"], "archive_sha256": OUTER_SHA, "original_compiler": WINDOWS,
          "accepted_windows_object_sha256": accepted_object, "nested_archive_sha256": INNER_SHA, "original_receipt_sha256": digest(original_receipt),
          "linux_compiler": version, "command": command, "stdout": (output / "linux-aggregate.log").read_text(),
          "linux_aggregate_sha256": digest((build / (UPPER + ".olean")).read_bytes()),
          "aggregate_source_sha256": UPPER_SHA, "axioms": axioms, "exit_status": 0}
(output / "linux-aggregate.json").write_text(json.dumps(replay, indent=2) + "\n")
print(json.dumps(replay), flush=True)
