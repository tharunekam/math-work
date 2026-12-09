"""Install the pinned native Windows Lean release and exact Mathlib dependencies."""
from pathlib import Path
import json
import os
import runpy
import subprocess

ROOT = Path.cwd()
RESULTS = ROOT / "results"
FORMAL = ROOT / "formal"
FORMAL_COMMIT = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MATHLIB_COMMIT = "0df444a360eaa60ab8c11dca51a86af692955474"
KERNEL = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"


def git(directory, *args):
    return subprocess.check_output(["git", "-C", str(directory), *args], text=True).strip()


RESULTS.mkdir(exist_ok=True)
assert git(FORMAL, "rev-parse", "HEAD") == FORMAL_COMMIT
loader = ROOT / "native-loader/research/math-fleet/workers/w843/late-primes/admissible-components/review/windows/check.py"
assert git(ROOT / "native-loader", "hash-object", str(loader)) == "8c0b8fb00eb8392100d37c716d3695d96b1bbb6f"
runtime = runpy.run_path(str(loader))
runtime["TEMP"].mkdir(exist_ok=True)
lean = runtime["toolchain"]()
os.environ["PATH"] = str(lean.parent) + os.pathsep + os.environ["PATH"]
version = subprocess.check_output([lean, "--version"], text=True).strip()
assert "version 4.33.1" in version and KERNEL in version
(RESULTS / "toolchain.txt").write_text(version + "\n", encoding="utf-8")
with (RESULTS / "cache.log").open("wb") as log:
    subprocess.run([lean.parent / "lake.exe", "exe", "cache", "get"], cwd=FORMAL,
                   stdout=log, stderr=subprocess.STDOUT, check=True)
manifest = json.loads((FORMAL / "lake-manifest.json").read_bytes())
packages = {p["name"]: p["rev"] for p in manifest["packages"] if p["type"] == "git"}
assert packages["mathlib"] == MATHLIB_COMMIT
for name, rev in packages.items():
    assert git(FORMAL / ".lake/packages" / name, "rev-parse", "HEAD") == rev
record = {"lean": version, "formal": FORMAL_COMMIT, "packages": packages,
          "release": runtime["ASSET"], "loader_blob": "8c0b8fb00eb8392100d37c716d3695d96b1bbb6f"}
(RESULTS / "platform.json").write_text(json.dumps(record, indent=2) + "\n", encoding="utf-8")
with Path(os.environ["GITHUB_ENV"]).open("a", encoding="utf-8") as variables:
    print("EIGHT_LEAN_BIN=" + str(lean.parent), file=variables)
print(version)
