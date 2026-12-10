"""Check the one-file paired-tree reduction against H2 with no local Lean dependencies."""
import json
import os
from pathlib import Path
import sys

CAPSULE_SHA256 = "841c82930c10503ba1382dc451166365e4c3ea46f23e045b257bec6902ea9136"

from assemble import assemble, capsule_file, hash_bytes

Path("pinned_programs.py").write_text(capsule_file("pinned_programs.py"))
sys.path.insert(0, str(Path.cwd()))
import pinned_programs

compiler = pinned_programs.verify_environment()
out = Path("results").resolve()
out.mkdir(exist_ok=True)
def digest(path):
    return hash_bytes(path.read_bytes())

# The verifier prepends cwd and results to LEAN_PATH. A clean worktree
# prevents source packages from taking precedence over their full Lake
# artifacts (including IR for initialization and module linters).
lake_lib = Path(".lake/build/lib/lean").resolve()
assert (lake_lib/"FormalConjecturesUtil.olean").is_file()
assert (lake_lib/"FormalConjectures/ErdosProblems/64.olean").is_file()
for src in sorted(Path("OMAReductions").glob("*.lean")):
    obj = lake_lib / "OMAReductions" / src.with_suffix(".olean").name
    assert obj.is_file(), obj
    print("Verified prerequisite build", obj.name, digest(obj), flush=True)
old_path = [str(Path(p).resolve()) for p in os.environ["LEAN_PATH"].split(os.pathsep) if p]
os.environ["LEAN_PATH"] = os.pathsep.join([str(lake_lib), *old_path])
replay = Path("isolated_replay").resolve()
replay.mkdir()
# The pinned verifier checks both git commits from its working directory
# after each compilation. Retain access to the original dependency checkout.
(replay/".lake").symlink_to(Path(".lake").resolve(), target_is_directory=True)
os.chdir(replay)
assert pinned_programs.verify_environment() == compiler


source, inputs = assemble()
name = "TwinAssembly"
file = out / (name + ".lean")
file.write_text(source)
report = {
    "session_id": "sess-20261210-0059-a615",
    "status": "CHECKING",
    "scope": "The binary search, two-tree incidence reduction, and five-center classification in one file. Conditional on the start and nonbinary closure theorems.",
    "compiler": compiler,
    "formal_commit": pinned_programs.FORMAL,
    "mathlib_commit": pinned_programs.MATHLIB,
    "worker_commit": os.environ.get("GITHUB_SHA"),
    "workflow_run": os.environ.get("GITHUB_RUN_ID"),
    "capsule_sha256": CAPSULE_SHA256,
    "upstream": (out / "upstream-commit").read_text().strip(),
    "prerequisite_blob": (out / "prerequisite-blob").read_text().strip(),
    "bytes": len(source.encode()),
    "source_sha256": digest(file),
    "inputs": inputs,
}
print("Assembled", report["bytes"], "bytes", report["source_sha256"], flush=True)
try:
    pinned_programs.compile_module(name, file, out, timeout=1800)
    report["status"] = "KERNEL_VERIFIED_CONDITIONAL"
except Exception as e:
    report["status"] = "FAILED"
    report["error"] = str(e)
    raise
finally:
    (out / "receipt.json").write_text(json.dumps(report, indent=2) + "\n")
    for path in [out/"TwinAssembly.stdout", out/"TwinAssembly.json", out/"receipt.json"]:
        if path.is_file():
            print("BEGIN " + path.name, flush=True)
            print(path.read_text(), flush=True)
            print("END " + path.name, flush=True)
