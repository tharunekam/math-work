"""Compile an immutable Vega16 adapter and freshly check its declared outputs."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path.cwd()
HERE = Path(__file__).resolve().parent
FORMAL = ROOT / "formal"
EVIDENCE = ROOT / "evidence"
RESULT = ROOT / "result"
MODULES = ROOT / "fold-modules"
ALLOWED = {"Classical.choice", "Quot.sound", "propext"}


def sha(data):
    return hashlib.sha256(data).hexdigest()


def main():
    manifest = json.loads((HERE / sys.argv[1]).read_bytes())
    assert subprocess.check_output(["git", "-C", str(EVIDENCE), "rev-parse", "HEAD"], text=True).strip() == manifest["source_commit"]
    runtime = json.loads((ROOT / "support/runtime.json").read_bytes())["vars"]
    env = {**os.environ, **runtime, "LEAN_PATH": str(MODULES) + os.pathsep + runtime["LEAN_PATH"]}
    compiler = subprocess.check_output(["lean", "--version"], cwd=FORMAL, env=env, text=True).strip()
    assert "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in compiler
    MODULES.mkdir()
    RESULT.mkdir(exist_ok=True)
    names = []
    for row in manifest["modules"]:
        name = row["module"]
        original = (EVIDENCE / row["path"]).read_bytes()
        oid = hashlib.sha1(b"blob " + str(len(original)).encode() + b"\0" + original).hexdigest()
        assert oid == row["git_blob"] and len(original) == row["bytes"]
        raw = (HERE / row["replacement"]).read_bytes() if "replacement" in row else original
        (MODULES / (name + ".lean")).write_bytes(raw)
        names.append(name)
    targets = manifest["targets"]
    text = "import " + names[-1] + "\n" + "".join("#check " + t + "\n#print axioms " + t + "\n" for t in targets)
    (MODULES / "FreshFold.lean").write_text(text)
    records = {}
    for name in names + ["FreshFold"]:
        src = MODULES / (name + ".lean")
        obj = MODULES / (name + ".olean")
        command = ["lean", "-j1", "--root=" + str(MODULES), "-o", str(obj), str(src)]
        job = subprocess.run(command, cwd=FORMAL, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=2400)
        (RESULT / (name + ".log")).write_bytes(job.stdout)
        print(name, job.returncode, job.stdout.decode(errors="replace"), flush=True)
        job.check_returncode()
        assert b"sorryAx" not in job.stdout and b"declaration uses 'sorry'" not in job.stdout
        records[name] = dict(command=command, exit=job.returncode, source_sha256=sha(src.read_bytes()),
                             olean_sha256=sha(obj.read_bytes()), stdout_sha256=sha(job.stdout))
    stdout = (RESULT / "FreshFold.log").read_text()
    axioms = {}
    for target in targets:
        match = re.search(re.escape("'" + target + "' depends on axioms:") + r"\s*\[([^\]]+)\]", stdout)
        assert match, target
        deps = {x.strip() for x in match[1].split(",")}
        assert deps <= ALLOWED, deps
        axioms[target] = sorted(deps)
    out = dict(commit=os.environ["GITHUB_SHA"], source=manifest["source_commit"], compiler=compiler, modules=records,
               targets=targets, fresh_stdout=stdout, axioms=axioms)
    (RESULT / "registered-fold.json").write_text(json.dumps(out, indent=2) + "\n")


if __name__ == "__main__":
    main()
