"""Rebuild the five exact submissions on the audited upstream base and restore its locked Mathlib."""
from hashlib import sha1, sha256
import json
import os
from pathlib import Path
import runpy
import subprocess
import sys

ROOT = Path.cwd()
AREA = Path(__file__).resolve().parent
CONTRACT = json.loads((AREA / "inputs.json").read_bytes())
WORK = ROOT / "evidence/research/math-fleet/workers/w843/research"
RESULT = ROOT / "result"
FORMAL = ROOT / "formal"
LOADER = "research/math-fleet/workers/w843/late-primes/admissible-components/review/windows/check.py"


def git(directory, *args):
    return subprocess.check_output(["git", "-C", str(directory), *args], text=True, encoding="utf-8").strip()


def save(name, data):
    (RESULT / name).write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8", newline="\n")


def check(command, directory=None):
    subprocess.run(list(map(str, command)), cwd=directory, check=True)


def main():
    RESULT.mkdir()
    for checkout, expected in [
        ("harness",os.environ["GITHUB_SHA"]),
        ("canonical","c4d7657dd68756f54901d321e0d3096f5e29885e"),
        ("formal",CONTRACT["formal"]),
        ("native-loader","4242bf1879c6f38bc3a3e2f9ce9e295429f1c2cf")]:
        if git(ROOT/checkout,"rev-parse","HEAD")!=expected:
            raise ValueError("unexpected exact fork or harness")
    check([sys.executable,"-X","utf8","-I",AREA/"fork_check.py"])
    loader_file = ROOT / "native-loader" / LOADER
    raw = loader_file.read_bytes()
    if sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest() != "8c0b8fb00eb8392100d37c716d3695d96b1bbb6f":
        raise ValueError("native release loader differs")
    loader = runpy.run_path(str(loader_file))
    loader["TEMP"].mkdir(exist_ok=True)
    lean = loader["toolchain"]()
    os.environ["PATH"] = str(lean.parent) + os.pathsep + os.environ["PATH"]
    version = subprocess.check_output([lean, "--version"], text=True, encoding="utf-8").strip()
    if CONTRACT["kernel"] not in version or "version 4.33.1" not in version:
        raise ValueError("unexpected native compiler")
    with (RESULT / "cache.log").open("wb") as log:
        subprocess.run([lean.parent / "lake.exe", "exe", "cache", "get"], cwd=FORMAL,
                       stdout=log, stderr=subprocess.STDOUT, check=True)
    pins = json.loads((FORMAL / "lake-manifest.json").read_bytes())["packages"]
    for pkg in pins:
        if pkg["type"] == "git" and git(FORMAL / ".lake/packages" / pkg["name"], "rev-parse", "HEAD") != pkg["rev"]:
            raise ValueError("unexpected locked checkout for " + pkg["name"])
    if git(FORMAL / ".lake/packages/mathlib", "rev-parse", "HEAD") != CONTRACT["mathlib"]:
        raise ValueError("unexpected Mathlib revision")
    save("platform.json", {"lean":version, "lean_sha256":sha256(lean.read_bytes()).hexdigest(),
         "archive":loader["ASSET"], "formal":CONTRACT["formal"], "mathlib":CONTRACT["mathlib"],
         "locked_packages":{p["name"]:p["rev"] for p in pins if p["type"]=="git"}})
    with Path(os.environ["GITHUB_ENV"]).open("a", encoding="utf-8", newline="\n") as env:
        env.write("W843_LEAN_BIN="+str(lean.parent)+"\n")
    print(version, flush=True)


if __name__=="__main__": main()
