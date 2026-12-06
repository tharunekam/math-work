"""Audit the geometric proof interfaces and the bipartite corollary against the original W402 build."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time


ROOTS = ["ConditionalRows", "GrowthMarkedRows", "MarkedSaturation", "BipartiteFour", "BipartiteFourFinal", "DegreeDeficit", "DegreeDeficitFinal"]
STANDARD = {"propext", "Classical.choice", "Quot.sound"}


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def main(worker, mathlib, work):
    inputs = json.loads((worker / "checker/geometric-interface-inputs.json").read_bytes())
    target = json.loads((worker / "checker/final-47635105321/receipt.json").read_bytes())
    if digest((work / "W402Final.olean").read_bytes()) != target["olean_sha256"]:
        raise ValueError("full theorem object differs from its original successful kernel run")
    native = subprocess.check_output(["elan", "which", "lean"], cwd=mathlib).decode().strip()
    version = subprocess.check_output([native, "--version"]).decode().strip()
    if "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" not in version:
        raise ValueError("incorrect Lean build")
    report = work / "interface-receipts"
    report.mkdir()
    (report / "lean-version.txt").write_text(version+"\n", encoding="utf-8")
    required = set()
    for row in inputs.values():
        content = (worker / row["path"]).read_bytes()
        if digest(content) != row["sha256"]:
            raise ValueError("source changed at "+row["path"])
        required.update(re.findall(r"^import (Mathlib\.[\w.]+)$", content.decode(), flags=re.MULTILINE))
    with (report / "cache.log").open("wb") as out:
        subprocess.run(["lake", "exe", "cache", "get", *sorted(required)], cwd=mathlib, check=True,
                       stdout=out, stderr=subprocess.STDOUT)
    lean_path = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=mathlib).decode().strip()
    env = dict(os.environ)
    env["LEAN_PATH"] = os.pathsep.join([str(work)] + [str((mathlib/p).resolve()) for p in lean_path.split(os.pathsep) if p])
    finished = {"Init": True, "ExplicitGraphCore": True, "W402Final": True}

    def compile_module(name):
        if name in finished:
            return finished[name]
        row = inputs[name]
        dependencies = [compile_module(i) for i in row["imports"]]
        if not all(dependencies):
            finished[name] = False
            return False
        source, obj = work / (name+".lean"), work / (name+".olean")
        original = (worker / row["path"]).read_bytes()
        if obj.is_file() and source.is_file() and digest(source.read_bytes()) == row["sha256"] and name not in ROOTS:
            finished[name] = True
            return True
        if obj.exists():
            raise ValueError("reconstruction would overwrite an unverified existing object: "+name)
        source.write_bytes(original)
        command = [native, "-j1"]
        if name in ROOTS:
            command.append("-DwarningAsError=true")
        command.extend(["-o", obj.name, source.name])
        start = time.monotonic()
        proc = subprocess.run(command, cwd=work, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        elapsed = time.monotonic()-start
        (report / (name+".log")).write_bytes(proc.stdout)
        text = proc.stdout.decode("utf-8", errors="replace")
        reports = {decl: [x.strip() for x in axioms.split(",")] for decl, axioms in
                   re.findall(r"'([^']+)' depends on axioms: \[([^\]]+)\]", text)}
        expected = re.findall(r"^#print axioms ([\w.]+)$", original.decode(), flags=re.MULTILINE)
        accepted = proc.returncode == 0 and obj.is_file() and all(set(a) <= STANDARD for a in reports.values())
        if name in ROOTS:
            accepted = accepted and len(reports) == len(expected) and all(
                any(actual == want or actual.endswith("."+want) for actual in reports) for want in expected)
        result = {"module":name, "source_sha256":row["sha256"], "version":version,
                  "command":command, "exit":proc.returncode, "seconds":elapsed, "stdout_sha256":digest(proc.stdout),
                  "axioms":reports, "accepted":accepted, "olean_sha256":digest(obj.read_bytes()) if obj.is_file() else None}
        (report / (name+".json")).write_text(json.dumps(result, indent=2)+"\n", encoding="utf-8")
        print("W402_INTERFACE "+json.dumps(result), flush=True)
        if not accepted:
            print(text, flush=True)
        finished[name] = accepted
        return accepted

    outcomes = {m: compile_module(m) for m in ROOTS}
    (report / "outcomes.json").write_text(json.dumps(outcomes, indent=2)+"\n", encoding="utf-8")
    return 0 if all(outcomes.values()) else 1


if __name__ == "__main__":
    raise SystemExit(main(*(Path(x).resolve() for x in sys.argv[1:4])))
