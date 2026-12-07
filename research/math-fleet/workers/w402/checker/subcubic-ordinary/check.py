"""Replay the two physical graph enumerators and check a conditional Lean theorem."""
from hashlib import sha1, sha256
import json
import os
import re
import time
from pathlib import Path
import runpy
import subprocess
import sys

ROOT = Path.cwd()
AREA = Path(__file__).resolve().parent
CONTRACT = json.loads((AREA / "inputs.json").read_bytes())
WORK = ROOT / "evidence/research/math-fleet/workers/w402"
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
    RESULT.mkdir(exist_ok=True)
    sources = WORK / "unseeded-pair/degree-star"
    for path, expected in [(ROOT / "evidence", CONTRACT["worker"]), (FORMAL, CONTRACT["formal"]),
                           (ROOT / "native-loader", CONTRACT["loader"])]:
        if git(path, "rev-parse", "HEAD") != expected:
            raise ValueError("source checkout differs")
    with (RESULT / "physical.log").open("wb") as log:
        subprocess.run(["node", sources / "verify.mjs"], stdout=log, stderr=subprocess.STDOUT, check=True)
    combined = (sources / "SubcubicResearch.lean").read_bytes()
    if sha256(combined).hexdigest() != CONTRACT["source_sha256"]:
        raise ValueError("frozen source differs")
    marker = b"namespace W402.SubcubicData\n"
    if combined.count(marker) != 1:
        raise ValueError("certificate section differs")
    before, after = combined.split(marker, 1)
    modules = [("SubcubicKernel", before), ("SubcubicEval", b"import SubcubicKernel\n\n" + marker + after)]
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
    env = os.environ.copy()
    lake = lean.parent / "lake.exe"
    initialized = subprocess.check_output([lake, "env", sys.executable, "-c", "import os; print(os.environ['LEAN_PATH'])"], cwd=FORMAL, env=env)
    paths = [str((FORMAL / item).resolve()) for item in initialized.decode("utf-8").strip().split(os.pathsep) if item]
    env["LEAN_PATH"] = os.pathsep.join([str(RESULT.resolve()), *paths])
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    for module, raw in modules:
        src, obj = RESULT / (module+".lean"), RESULT / (module+".olean")
        src.write_bytes(raw)
        cmd = [str(lean), "-j1", "-DwarningAsError=true", "-o", obj.name, src.name]
        started = time.monotonic()
        with (RESULT / (module+".stdout")).open("wb") as stdout, (RESULT / (module+".stderr")).open("wb") as stderr:
            code = subprocess.run(cmd, cwd=RESULT, env=env, stdout=stdout, stderr=stderr).returncode
        elapsed = time.monotonic() - started
        output = (RESULT / (module+".stdout")).read_bytes().decode("utf-8", "replace")
        err = (RESULT / (module+".stderr")).read_bytes()
        names = re.findall(r"^#print axioms (\S+)", raw.decode("utf-8"), re.M)
        reports = {}
        for name in names:
            no = "'"+name+"' does not depend on any axioms" in output
            group = re.search(r"'"+re.escape(name)+r"' depends on axioms: \[([^\]]*)\]", output, re.S)
            if no:
                reports[name] = []
            elif group:
                reports[name] = [item.strip() for item in group.group(1).split(",") if item.strip()]
        good = (code == 0 and obj.is_file() and obj.stat().st_size > 0 and not err and
                len(names) == len(reports) and all(set(row) <= allowed for row in reports.values()))
        record = {"module":module, "command":cmd, "exit":code, "elapsed_seconds":elapsed, "passed":good,
                  "source_sha256":sha256(raw).hexdigest(), "input_commit":CONTRACT["worker"],
                  "compiler":version, "expected":names, "axioms":reports,
                  "olean_sha256":sha256(obj.read_bytes()).hexdigest() if obj.is_file() else None}
        save(module+".json", record)
        print(json.dumps(record), flush=True)
        if not good:
            print(output[-16000:], flush=True)
            if err:
                print(err.decode("utf-8","replace")[-8000:], flush=True)
            raise RuntimeError(module+" did not pass")


if __name__ == "__main__":
    main()
