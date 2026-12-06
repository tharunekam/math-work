"""Restore the pinned Windows Lean and Mathlib environment used by the original receipts."""
from hashlib import sha1, sha256
import json
import os
from pathlib import Path
import runpy
import subprocess
import sys

here = Path(__file__).resolve()
late = here.parents[2]
original = runpy.run_path(str(late / "review/windows/canonical.py"))
head, check, save = (original[key] for key in ("head", "checked_command", "save"))
evidence, formal, out = (original[key] for key in ("EVIDENCE", "FORMAL", "RESULT"))
out.mkdir(exist_ok=True)
assert head(evidence) == os.environ["GITHUB_SHA"]
assert head(formal) == original["FORMAL_COMMIT"]
assert sha256((formal / "lake-manifest.json").read_bytes()).hexdigest() == original["MANIFEST_SHA"]
assert (formal / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.33.1"
loader_root = Path.cwd() / "native-loader"
assert head(loader_root) == original["LOADER_COMMIT"]
loader = loader_root / original["LOADER_PATH"]
raw = loader.read_bytes()
assert sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest() == original["LOADER_BLOB"]
native = runpy.run_path(str(loader))
native["TEMP"].mkdir(parents=True)
lean = native["toolchain"]()
version = subprocess.check_output([str(lean), "--version"], text=True, encoding="utf-8").strip()
assert original["KERNEL"] in version and "version 4.33.1" in version
lake = lean.parent / "lake.exe"
env = dict(os.environ, PATH=str(lean.parent) + os.pathsep + os.environ["PATH"])
save(out / "runtime.json", {"worker": head(evidence), "formal": head(formal), "lean": version,
     "asset": native["ASSET"], "compiler_sha256": sha256(lean.read_bytes()).hexdigest()})
check([lake, "exe", "cache", "get"], env, "mathlib-cache")
for package in json.loads((formal / "lake-manifest.json").read_bytes())["packages"]:
    if package["type"] == "git":
        assert head(formal / ".lake/packages" / package["name"]) == package["rev"]
assert head(formal / ".lake/packages/mathlib") == original["MATHLIB_COMMIT"]
check([lake, "build", "FormalConjectures/ErdosProblems/687.lean"], env, "canonical-import")
check([lake, "env", sys.executable, "-X", "utf8", "-I", here.with_name("verify.py"),
       late, out], env, "canonical-split-transfers")
