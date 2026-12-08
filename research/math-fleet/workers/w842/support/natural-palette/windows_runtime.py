"""Prepare the official native Windows compiler and the immutable registered statement."""
from pathlib import Path
import hashlib
import json
import os
import runpy
import subprocess
import sys
import urllib.request

ROOT = Path.cwd().resolve()
FORMAL = ROOT / "formal"
RESULT = ROOT / "result"
RESULT.mkdir(exist_ok=True)
LOADER = ROOT / "loader/research/math-fleet/workers/w843/late-primes/admissible-components/review/windows/check.py"

def git_blob(data):
    return hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest()

def git(path, *args):
    return subprocess.check_output(["git", "-C", str(path), *args], text=True).strip()

assert git(ROOT / "evidence", "rev-parse", "HEAD") == os.environ["GITHUB_SHA"]
assert git(FORMAL, "rev-parse", "HEAD") == os.environ["FORMAL"]
assert git_blob(LOADER.read_bytes()) == "8c0b8fb00eb8392100d37c716d3695d96b1bbb6f"
api = runpy.run_path(str(LOADER))
api["TEMP"].mkdir(exist_ok=True)
lean = api["toolchain"]()
version = subprocess.check_output([lean, "--version"], text=True).strip()
assert "4.33.1" in version and "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version
print(version, flush=True)
os.environ["PATH"] = str(lean.parent) + os.pathsep + os.environ["PATH"]
lake = lean.parent / "lake.exe"
for attempt in range(3):
    with (RESULT / f"cache-{attempt}.log").open("wb") as log:
        cache = subprocess.run([lake, "exe", "cache", "get"], cwd=FORMAL,
                               stdout=log, stderr=subprocess.STDOUT, timeout=1800)
    if cache.returncode == 0:
        break
else:
    raise RuntimeError("pinned Mathlib cache restore failed")
manifest = json.loads((FORMAL / "lake-manifest.json").read_bytes())
pins = {p["name"]: p["rev"] for p in manifest["packages"] if p["type"] == "git"}
for name, rev in pins.items():
    assert git(FORMAL / ".lake/packages" / name, "rev-parse", "HEAD") == rev, name
assert pins["mathlib"] == os.environ["MATHLIB"]
default = subprocess.check_output(
    [lake, "env", sys.executable, "-I", "-c", "import os; print(os.environ['LEAN_PATH'])"],
    cwd=FORMAL, text=True, encoding="utf-8").strip()
paths = [str(FORMAL), *(str((FORMAL / p).resolve()) for p in default.split(os.pathsep) if p)]
os.environ["LEAN_PATH"] = os.pathsep.join(paths)
srcpath = "statements/opg-exact-colorings-of-graphs.lean"
url = f"https://raw.githubusercontent.com/lefttosolve2/open-math-agents/{os.environ['CANONICAL']}/{srcpath}"
with urllib.request.urlopen(url, timeout=60) as response:
    statement = response.read()
assert git_blob(statement) == "9eaebb11215b51e094fb28ad5d06538766b06780"
source = Path("OMAStatements/S_opg_exact_colorings_of_graphs.lean")
(FORMAL / source).parent.mkdir(exist_ok=True)
(FORMAL / source).write_bytes(statement)
args = [str(lean), "-j2", "--root=.", "-o", str(source.with_suffix(".olean")), str(source)]
compiled = subprocess.run(args, cwd=FORMAL, text=True, encoding="utf-8", capture_output=True, timeout=900)
record = dict(lean_version=version, authenticated_asset=api["ASSET"], formal=os.environ["FORMAL"],
              packages=pins, canonical=os.environ["CANONICAL"], statement_path=srcpath,
              statement_git_blob=git_blob(statement), statement_sha256=hashlib.sha256(statement).hexdigest(),
              command=args, exit_status=compiled.returncode, stdout=compiled.stdout, stderr=compiled.stderr)
(RESULT / "windows-runtime.json").write_text(json.dumps(record, indent=2)+"\n", encoding="utf-8")
print(compiled.stdout, compiled.stderr, flush=True)
compiled.check_returncode()
with Path(os.environ["GITHUB_ENV"]).open("a", encoding="utf-8") as env:
    print("W842_NATIVE_LEAN=" + str(lean), file=env)
    print("W842_LEAN_PATH=" + os.environ["LEAN_PATH"], file=env)
