"""Check a disjoint subset of the exact eleven-vertex certificates under the pinned Lean kernel."""
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import subprocess
import sys


def git_blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def run_checked(args, cwd, work, label):
    (work / (label + ".command.json")).write_text(json.dumps(args) + "\n")
    with (work / (label + ".stdout")).open("wb") as out, (work / (label + ".stderr")).open("wb") as err:
        result = subprocess.run(args, cwd=cwd, stdout=out, stderr=err)
    (work / (label + ".exit")).write_text(str(result.returncode) + "\n")
    if result.returncode:
        raise ValueError(f"{label} exited {result.returncode}")


def main(root, output, shard):
    request_path = root / "hosted-check/case-request.json"
    request = json.loads(request_path.read_text())
    if not 0 <= shard < request["shards"]:
        raise ValueError("Invalid shard")
    run = (root / request["source_dir"]).resolve()
    run.relative_to(root.resolve())
    output.mkdir(parents=True, exist_ok=True)
    build = output.parent / ("case-oleans-" + str(shard))
    (build / "FleetHelpers").mkdir(parents=True, exist_ok=True)
    os.environ["LEAN_PATH"] = str(build.resolve())
    (output / "request.json").write_bytes(request_path.read_bytes())
    run_checked(["lean", "--version"], run, output, "compiler")
    if request["lean_commit"] not in (output / "compiler.stdout").read_text():
        raise ValueError("Unexpected Lean compiler commit")
    spec = importlib.util.spec_from_file_location("worker_helpers", root / "hosted-check/check.py")
    checker = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(checker)

    cases = request["cases"][shard::request["shards"]]
    modules = request["core"] + cases
    verified = []
    for row in modules:
        module = row["module"]
        if not re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*", module):
            raise ValueError("Invalid Lean module")
        path = "FleetHelpers/" + module + ".lean"
        data = (run / path).read_bytes()
        if git_blob(data) != row["sha"]:
            raise ValueError("Source hash mismatch: " + path)
        checker.no_placeholders(data.decode())
        flags = ["lean", "-j1", "-DElab.async=false", "-DwarningAsError=true", "--json"]
        run_checked(flags + ["-o", str((build / path).with_suffix(".olean").resolve()), path],
                    run, output, module)
        verified.append({"path": path, "git_blob": row["sha"], "sha256": hashlib.sha256(data).hexdigest()})
    (output / "verified_sources.json").write_text(json.dumps(verified, indent=2) + "\n")
    declarations = [row["declaration"] for row in cases]
    if len(set(declarations)) != len(cases) or any(not re.fullmatch(r"FleetHelpers\.[A-Za-z0-9_.]+", d)
                                                   for d in declarations):
        raise ValueError("Invalid or duplicate axiom-audit declaration")
    imports = ["import FleetHelpers." + row["module"] for row in cases]
    audit = output / "CaseAudit.lean"
    audit.write_text("\n".join(imports + ["#print axioms " + d for d in declarations]) + "\n")
    run_checked(["lean", "-j1", "-DElab.async=false", "-DwarningAsError=true", "--json", audit.name],
                output, output, "axioms")
    messages = [json.loads(s) for s in (output / "axioms.stdout").read_text().splitlines() if s.strip()]
    footprints = {}
    for line, name in enumerate(declarations, len(imports) + 1):
        item = [m["data"].strip() for m in messages if m.get("severity") == "information"
                and m.get("pos", {}).get("line") == line and m.get("fileName") == audit.name]
        if item == [f"'{name}' does not depend on any axioms"]:
            axioms = []
        elif len(item) == 1:
            pattern = "'" + re.escape(name) + r"' depends on axioms: \[([^\]]*)\]"
            match = re.fullmatch(pattern, item[0])
            if not match:
                raise ValueError(f"Unrecognized axiom report for {name}: {item}")
            axioms = [a.strip() for a in match[1].split(",") if a.strip()]
        else:
            raise ValueError(f"Missing or repeated report for {name}")
        if set(axioms) - {"propext", "Classical.choice", "Quot.sound"}:
            raise ValueError(f"Unapproved axioms in {name}")
        footprints[name] = axioms
    (output / "footprints.json").write_text(json.dumps(footprints, indent=2) + "\n")
    print(f"Verified {len(cases)} cases in shard {shard}.")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve(), int(sys.argv[3]))
