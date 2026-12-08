"""Replay the four additional modules using the pinned setup from replay.py."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

root = Path.cwd()
stage = root / "stage"
work = stage / "extended"
results = root / "results"
evidence = root / "evidence"
work.mkdir(parents=True, exist_ok=True)
base = json.loads((results / "receipt.json").read_text()) if (results / "receipt.json").exists() else {}
path_log = results / "lean-path.stdout"
paths = [str((root / "formal" / p).resolve()) for p in
         path_log.read_text().strip().split(os.pathsep) if p] if path_log.is_file() else []
env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(work), str(stage), *paths]))
plans = {
    "ExtendedSeed53": ("ExtendedSeed53", [], {"powSteps_spec", "seed_dvd"}),
    "ExtendedSeed53Multiples": ("ExtendedSeed53", ["ExtendedSeed53"], {"seed_dvd_odd_multiple"}),
    "BinaryLeastPrimeCertificates": ("BinaryLeastPrime53", ["Unitary53OddPaths"], {"excludes", "finite_alternatives"}),
    "Level18ExtendedExclusions": ("Extended53", ["Unitary53OddPaths", "ExtendedSeed53"], {"exclusions"}),
}
allowed = {"propext", "Classical.choice", "Quot.sound"}
statuses = {}


def replay(module, namespace, dependencies, required):
    dest = results / "extended" / module
    dest.mkdir(parents=True, exist_ok=True)
    receipt = {key: base[key] for key in ("lean_version", "evidence_commit", "canonical_commit",
                                          "formal_commit", "mathlib_commit") if key in base}
    receipt.update(module=module, checkout=os.getenv("GITHUB_SHA"), status="running", commands=[])
    def save():
        (dest / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
    def run(label, args):
        stdout, stderr = dest / (label + ".stdout"), dest / (label + ".stderr")
        with stdout.open("w") as out, stderr.open("w") as err:
            result = subprocess.run(args, cwd=work, env=env, stdout=out, stderr=err)
        receipt["commands"].append(dict(args=args, exit_code=result.returncode,
                                        stdout=stdout.name, stderr=stderr.name))
        save()
        if result.returncode:
            raise RuntimeError(f"{label} exited {result.returncode}")
        return stdout

    save()
    try:
        source = evidence / "lemmas" / (module + ".lean")
        contents = source.read_bytes()
        receipt["source"] = str(source.relative_to(evidence))
        receipt["sha256"] = hashlib.sha256(contents).hexdigest()
        (dest / source.name).write_bytes(contents)
        missing = [d for d in dependencies if (statuses.get(d) != "passed" if d in plans
                   else not paths or not (stage / (d + ".olean")).is_file())]
        if missing:
            receipt.update(status="blocked", dependencies=missing)
        else:
            shutil.copyfile(source, work / source.name)
            text = contents.decode()
            names = re.findall(r"^(?:theorem|lemma|def) ([A-Za-z0-9_']+)", text, re.M)
            if not required <= set(names) or len(names) != len(set(names)):
                raise ValueError("public declaration inventory mismatch")
            expected = {namespace + "." + name for name in names}
            receipt["declarations"] = sorted(expected)
            run("compile", ["lean", "-j1", "-DwarningAsError=true", "-o", module + ".olean", source.name])
            run("kernel", ["leanchecker", module])
            audit = (f"import {module}\n\n/-! Axiom audit for {module}. -/\n\n"
                     + "".join(f"#print axioms {name}\n" for name in sorted(expected)))
            audit_file = module + "Audit.lean"
            (work / audit_file).write_text(audit)
            (dest / audit_file).write_text(audit)
            log = run("axioms", ["lean", "-j1", "-DwarningAsError=true", audit_file])
            audited = {}
            for line in log.read_text().splitlines():
                m = re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])", line)
                if not m or m[1] in audited:
                    raise ValueError("unexpected axiom output: " + line)
                audited[m[1]] = m[2].split(", ") if m[2] else []
            receipt["axioms"] = audited
            if set(audited) != expected or any(set(a) - allowed for a in audited.values()):
                raise ValueError("axiom audit mismatch")
            receipt["status"] = "passed"
    except (OSError, ValueError, RuntimeError) as exc:
        receipt.update(status="failed", error=str(exc))
    save()
    print(module, receipt["status"], receipt.get("error", receipt.get("dependencies", "")), flush=True)
    return receipt["status"]


for name, (namespace, deps, required) in plans.items():
    statuses[name] = replay(name, namespace, deps, required)
sys.exit(any(s != "passed" for s in statuses.values()))
