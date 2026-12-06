"""Compile hash-bound Lean sources in a pinned Mathlib checkout and record every native result."""
import hashlib
import json
import re
import shutil
import subprocess
import sys
from pathlib import Path

def run(*args):
    p = subprocess.run(args, capture_output=True, text=True, encoding="utf-8")
    return {"command": list(args), "exit_code": p.returncode, "stdout": p.stdout, "stderr": p.stderr}

source, manifest, output = map(Path, sys.argv[1:])
spec = json.loads(manifest.read_text())
head = run("git", "rev-parse", "HEAD")
version = run("lean", "--version")
if head["stdout"].strip() != spec["mathlib"] or "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" not in version["stdout"]:
    raise ValueError("The installed project or toolchain differs from the manifest")
import os
import time
from datetime import datetime, timezone
roots = [Path(p) for p in os.environ["LEAN_PATH"].split(os.pathsep) if p]
def dependencies(raw):
    return re.findall(r"^import ([A-Za-z0-9_.]+)\s*$", raw.decode("utf-8"), re.M)
eligible = set()
skipped = {}
for name, item in spec["modules"].items():
    file = source / Path(*name.split(".")).with_suffix(".lean")
    raw = file.read_bytes()
    missing = []
    for dep in dependencies(raw):
        if dep in spec["modules"]:
            if dep not in eligible:
                missing.append(dep)
        elif not any((d / Path(*dep.split(".")).with_suffix(".olean")).is_file() for d in roots):
            missing.append(dep)
    if missing:
        skipped[name] = missing
    else:
        eligible.add(name)
print("NATIVE_ELIGIBLE", len(eligible), sorted(n for n in eligible if spec["modules"][n].get("target_dependency")), flush=True)
results = {"worker": spec["worker"], "upstream": spec["upstream"], "mathlib": head, "lean": version, "began_utc": datetime.now(timezone.utc).isoformat(), "unavailable": skipped, "modules": {}}
for name, item in spec["modules"].items():
    if name not in eligible:
        continue
    path = Path(*name.split(".")).with_suffix(".lean")
    path.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(source / path, path)
    raw = path.read_bytes()
    oid = hashlib.sha1(b"blob " + str(len(raw)).encode("ascii") + b"\0" + raw).hexdigest()
    if oid != item["blob"]:
        raise ValueError("Source changed at " + name)
    decls = item["decls"]
    obj = Path(".lake/build/lib/lean") / path.with_suffix(".olean")
    obj.parent.mkdir(parents=True, exist_ok=True)
    obj.unlink(missing_ok=True)
    blocked = [d for d in dependencies(raw) if d in spec["modules"] and not results["modules"].get(d, {}).get("passed")]
    if blocked:
        results["modules"][name] = {"source_blob": oid, "blocked_by": blocked, "passed": False}
        continue
    options = ["-DautoImplicit=false", "-DwarningAsError=true"] if decls else []
    answer = run("lean", "-j1", *options, "-o", str(obj), str(path))
    row = {"source_blob": oid, "source_sha256": hashlib.sha256(raw).hexdigest(), "compile": answer, "passed": False}
    if not answer["exit_code"] and obj.is_file():
        if decls:
            audit = Path("W863LocalAudit.lean")
            audit.write_text("import " + name + "\n" + "".join("#print axioms " + d + "\n" for d in decls))
            reply = run("lean", "-j1", "-DwarningAsError=true", str(audit))
            row["audit"] = reply
            matches = re.findall(r"^'([^\r\n]+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)[ \t]*$", reply["stdout"], re.M)
            row["axioms"] = {d: [v.strip() for v in av.split(",") if v.strip()] for d, av in matches}
            row["passed"] = (reply["exit_code"] == 0 and len(matches) == len(decls) and set(row["axioms"]) == set(decls)
                             and all(set(xs) <= {"propext", "Classical.choice", "Quot.sound"} for xs in row["axioms"].values()))
        else:
            row["passed"] = True
    results["modules"][name] = row
    output.write_text(json.dumps(results, ensure_ascii=True, separators=(",", ":")) + "\n")
    print("NATIVE_MODULE", name, answer["exit_code"], row["passed"], flush=True)
    if not row["passed"]:
        print("NATIVE_FAIL", name, json.dumps(answer["stdout"][:280] + answer["stderr"][:280]), flush=True)
results["selected_modules_passed"] = bool(results["modules"]) and all(
    row["passed"] for row in results["modules"].values()
)
results["passed"] = results["selected_modules_passed"] and set(results["modules"]) == set(spec["modules"])
output.write_text(json.dumps(results, ensure_ascii=True, separators=(",", ":")) + "\n")
print("NATIVE_WAVE_FINISHED", len(results["modules"]), results["passed"], flush=True)
