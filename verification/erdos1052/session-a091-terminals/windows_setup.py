"""Install the same pinned native release and dependencies as the verified W852 Windows runner."""
import hashlib
import json
import os
from pathlib import Path
import runpy
import subprocess

root = Path.cwd()
formal = root / "formal"
results = root / "results"
results.mkdir(exist_ok=True)
packet = root / os.environ["PACKET"]
request = json.loads((packet / "request.json").read_bytes())

def git(directory, *args):
    return subprocess.check_output(["git", "-C", str(directory), *args], text=True).strip()

assert git(root / "research", "rev-parse", "HEAD") == os.environ["GITHUB_SHA"]
assert git(root / "checker", "rev-parse", "HEAD") == request["base"]
assert git(formal, "rev-parse", "HEAD") == request["formal"]
assert json.loads((root / "checker/data/catalog.json").read_bytes())["meta"]["upstreamCommit"] == request["formal"]
for name, digest in request["proofs"].items():
    assert hashlib.sha256((packet / "proofs" / name).read_bytes()).hexdigest() == digest
loader_root = root / "native-loader"
loader = loader_root / "research/math-fleet/workers/w843/late-primes/admissible-components/review/windows/check.py"
assert git(loader_root, "rev-parse", "HEAD") == "4242bf1879c6f38bc3a3e2f9ce9e295429f1c2cf"
assert git(loader_root, "hash-object", str(loader)) == "8c0b8fb00eb8392100d37c716d3695d96b1bbb6f"
api = runpy.run_path(str(loader))
api["TEMP"].mkdir(exist_ok=True)
lean = api["toolchain"]()
os.environ["PATH"] = str(lean.parent) + os.pathsep + os.environ["PATH"]
version = subprocess.check_output([lean, "--version"], text=True).strip()
assert "version 4.33.1" in version and "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version
(results / "lean-version.txt").write_text(version + "\n", encoding="utf-8")
with (results / "cache.log").open("wb") as out:
    subprocess.run([lean.parent / "lake.exe", "exe", "cache", "get"], cwd=formal,
                   stdout=out, stderr=subprocess.STDOUT, check=True)
pins = {p["name"]: p["rev"] for p in json.loads((formal / "lake-manifest.json").read_bytes())["packages"] if p["type"] == "git"}
for name, rev in pins.items():
    assert git(formal / ".lake/packages" / name, "rev-parse", "HEAD") == rev
assert pins["mathlib"] == "0df444a360eaa60ab8c11dca51a86af692955474"
(results / "platform.json").write_text(json.dumps({"lean":version,"formal":request["formal"],"base":request["base"],"packages":pins},indent=2)+"\n",encoding="utf-8")
with Path(os.environ["GITHUB_ENV"]).open("a", encoding="utf-8") as out:
    print("CLEAN_LEAN_BIN=" + str(lean.parent), file=out)
