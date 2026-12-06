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
results = {"worker": spec["worker"], "upstream": spec["upstream"], "mathlib": head, "lean": version, "modules": {}}
for name, item in spec["modules"].items():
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
    options = ["-DautoImplicit=false", "-DwarningAsError=true"] if decls else []
    answer = run("lake", "env", "lean", *options, "-o", str(obj), str(path))
    row = {"source_blob": oid, "source_sha256": hashlib.sha256(raw).hexdigest(), "compile": answer, "passed": False}
    if not answer["exit_code"] and obj.is_file():
        if decls:
            audit = Path("W863LocalAudit.lean")
            audit.write_text("import " + name + "\n" + "".join("#print axioms " + d + "\n" for d in decls))
            reply = run("lake", "env", "lean", "-DwarningAsError=true", str(audit))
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
results["passed"] = all(row["passed"] for row in results["modules"].values())
output.write_text(json.dumps(results, ensure_ascii=True, separators=(",", ":")) + "\n")
print("W863_LOCAL_NATIVE", output.read_text().rstrip(), flush=True)
