"""Compile the finite-43 full-fuel path and trace a lost edge to the registered cutoff rule."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import time


ROOT = Path(os.environ["GITHUB_WORKSPACE"])
FORMAL = ROOT / "formal"
RESULT = ROOT / "results/full-fuel"
PLAN = json.loads((Path(__file__).parent / "kernel-plan.json").read_text())
OBJECTS = FORMAL / ".lake/build/lib/lean"
ALLOWED = {"Classical.choice", "propext", "Quot.sound"}


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def git_blob(source):
    raw = source.read_bytes()
    return hashlib.sha1(f"blob {len(raw)}\0".encode() + raw).hexdigest()


def save(record):
    (RESULT / "receipt.json").write_text(json.dumps(record, indent=2) + "\n", encoding="utf-8")


def run(name, argv, record, timeout):
    log = RESULT / (name + ".log")
    start = time.monotonic()
    with log.open("wb") as output:
        try:
            proc = subprocess.run(argv, cwd=FORMAL, stdout=output, stderr=subprocess.STDOUT, timeout=timeout)
            status = proc.returncode
        except subprocess.TimeoutExpired:
            status = "timeout"
    row = {"name": name, "argv": argv, "seconds": round(time.monotonic() - start, 3),
           "exit": status, "stdout_sha256": digest(log)}
    record["commands"].append(row)
    save(record)
    print(json.dumps(row), flush=True)
    if status != 0:
        print(log.read_text(encoding="utf-8", errors="replace")[-30000:], flush=True)
        raise RuntimeError(f"{name} exited {status}")
    return log


def main():
    RESULT.mkdir(parents=True, exist_ok=True)
    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    if PLAN["lean"] not in version or "version 4.33.1," not in version:
        raise RuntimeError(version)
    for directory, key in [("formal", "formal_conjectures"), ("canonical", "canonical"),
                           ("stream-source", "donor_source"), ("formal/.lake/packages/mathlib", "mathlib")]:
        rev = subprocess.check_output(["git", "-C", str(ROOT / directory), "rev-parse", "HEAD"], text=True).strip()
        if rev != PLAN[key]:
            raise RuntimeError(f"Unexpected {directory} commit {rev}")
    record = {"result": "CHECKING", "plan": PLAN, "lean_version": version, "run": os.environ["GITHUB_RUN_ID"],
              "driver_commit": os.environ["GITHUB_SHA"], "objects": {}, "commands": []}
    save(record)
    names = []
    for row in PLAN["modules"]:
        module = row["module"]
        original = ROOT / row["checkout"] / row["repository_path"]
        if git_blob(original) != row["blob"]:
            raise RuntimeError(f"Changed original source for {module}")
        relative = Path(*module.split("."))
        src = FORMAL / relative.with_suffix(".lean")
        obj = OBJECTS / relative.with_suffix(".olean")
        src.parent.mkdir(parents=True, exist_ok=True)
        obj.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(original, src)
        run(module, ["lake", "env", "lean", "-DwarningAsError=true", "-o", str(obj), str(src)], record, 1200)
        if not obj.is_file():
            raise RuntimeError(f"Missing {module} object")
        record["objects"][module] = {"source_sha256": digest(src), "olean_sha256": digest(obj)}
        names.extend(row.get("theorems", []))
        save(record)
    audit = FORMAL / "AuditFullFuel.lean"
    imports = PLAN.get("audit_imports", ["MathFleet.W406.RegisteredCutoff", "MathFleet.W406.RecipeFeasibility"])
    audit.write_text("".join("import " + x + "\n" for x in imports)
                     + "".join("#print axioms " + t + "\n" for t in names), encoding="utf-8")
    log = run("axioms", ["lake", "env", "lean", "-DwarningAsError=true", str(audit)], record, 600)
    printed = log.read_text(encoding="utf-8")
    checked = {}
    for theorem in names:
        matches = re.findall(r"^'" + re.escape(theorem) +
                             r"' (does not depend on any axioms|depends on axioms: \[([^\]]*)\])\s*$",
                             printed, re.M)
        if len(matches) != 1:
            raise RuntimeError(f"Missing or repeated axiom receipt for {theorem}")
        axioms = [s.strip() for s in matches[0][1].split(",") if s.strip()]
        if set(axioms) - ALLOWED:
            raise RuntimeError(f"Unexpected axioms for {theorem}: {axioms}")
        checked[theorem] = axioms
    record.update(result="KERNEL_VERIFIED", theorem_axioms=checked)
    save(record)
    print(printed, flush=True)


if __name__ == "__main__":
    main()
