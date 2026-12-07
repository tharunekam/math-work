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
    for checkout, expected in [("harness", os.environ["GITHUB_SHA"]), ("evidence", CONTRACT["proof_source"]),
            ("canonical", CONTRACT["base"]), ("formal", CONTRACT["formal"]),
            ("native-loader", "4242bf1879c6f38bc3a3e2f9ce9e295429f1c2cf"),
            ("graph", CONTRACT["graph"]["worker"])]:
        if git(ROOT / checkout, "rev-parse", "HEAD") != expected:
            raise ValueError("unexpected commit for " + checkout)
    built = ROOT / "packet"
    built.mkdir()
    manifest = json.loads((AREA / "manifest.json").read_bytes())
    if manifest["sha256_utf8_files"] != CONTRACT["files"] or manifest["base"] != CONTRACT["base"]:
        raise ValueError("clean replay plan differs")
    import shutil
    for name, entry in CONTRACT["files"].items():
        if name in ("H1","H4"):
            src = AREA / (name+".lean")
        elif name in ("H2","H3"):
            src = ROOT / "accepted-pairs" / ("research/math-fleet/workers/w843/research/prime-gap-versioned/"+name+".lean")
        else:
            src = WORK / "prime-gap-packet/Reduction.lean"
        raw = src.read_bytes()
        if sha256(raw).hexdigest() != entry["sha256"]:
            raise ValueError("unverified source " + name)
        (built / (name+".lean")).write_bytes(raw)
    (built/"manifest.json").write_bytes((AREA/"manifest.json").read_bytes())
    original_stage = WORK / "prime-gap-packet/prepare.py"
    raw = original_stage.read_bytes()
    if sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest() != "aab2a7cd490ce77c421f42c7003bc45e04c9cf58":
        raise ValueError("original clean-tree staging program differs")
    old = b'[sys.executable,"-I","tools/lint.py"'
    new = b'[sys.executable,"-X","utf8","-I","tools/lint.py"'
    if raw.count(old) != 1:
        raise ValueError("expected one native Python invocation of canonical lint")
    windows_stage = RESULT / "stage-with-utf8-lint.py"
    windows_stage.write_bytes(raw.replace(old, new))
    check([sys.executable, "-X", "utf8", "-I", windows_stage, built, ROOT / "canonical", RESULT])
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


def graph():
    row = CONTRACT["graph"]
    source = ROOT / "graph" / row["path"]
    raw = source.read_bytes()
    if sha256(raw).hexdigest() != row["sha256"] or git(ROOT / "graph", "hash-object", str(source)) != row["blob"]:
        raise ValueError("graph sidecar source differs")
    bin_path = Path(os.environ["W843_LEAN_BIN"])
    os.environ["PATH"] = str(bin_path) + os.pathsep + os.environ["PATH"]
    obj = RESULT / "EndpointCycles.olean"
    cmd = [str(bin_path/"lake.exe"), "env", "lean", "-j1", "-DwarningAsError=true", "--root="+str(source.parent),
           "-o",str(obj),str(source)]
    actual = subprocess.run(cmd, cwd=FORMAL, capture_output=True)
    (RESULT/"EndpointCycles.stdout").write_bytes(actual.stdout)
    (RESULT/"EndpointCycles.stderr").write_bytes(actual.stderr)
    record = {"source":row,"argv":cmd,"exit":actual.returncode,
              "stdout_sha256":sha256(actual.stdout).hexdigest(),"stderr_sha256":sha256(actual.stderr).hexdigest()}
    save("EndpointCycles.json",record)
    print(actual.stdout.decode("utf-8"),actual.stderr.decode("utf-8"),sep="",flush=True)
    if actual.returncode or actual.stderr or not obj.is_file():
        raise RuntimeError("independent graph proof check failed")
    reader = runpy.run_path(str(ROOT/"native-loader"/LOADER))["axioms"]
    record["axioms"] = {name:reader(actual.stdout.decode("utf-8"),name) for name in row["exports"]}
    record["object_sha256"]=sha256(obj.read_bytes()).hexdigest()
    save("EndpointCycles.json",record)


if __name__ == "__main__":
    (graph if sys.argv[1:] == ["graph"] else main)()
