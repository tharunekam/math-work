"""Compile the pinned W67 core modules and capture their kernel axiom reports."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
from datetime import datetime, timezone


def now():
    return datetime.now(timezone.utc).isoformat()


def command(argv, cwd, environment):
    completed = subprocess.run(argv, cwd=cwd, env=environment, stdout=subprocess.PIPE,
                               stderr=subprocess.STDOUT, text=True, check=False)
    return {"argv": argv, "cwd": str(cwd), "stdout": completed.stdout,
            "exit": completed.returncode}


def write_record(path, record):
    temporary = path.with_name(path.name + ".tmp")
    temporary.write_text(json.dumps(record, indent=2) + "\n")
    temporary.replace(path)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--receipt", required=True, type=Path)
    parser.add_argument("--module", action="append", default=[])
    parser.add_argument("--stream-modules", action="store_true", help="Emit complete line-delimited module receipts")
    parser.add_argument("--keep-going", action="store_true", help="Audit independent modules after a failure")
    args = parser.parse_args()
    root = Path(__file__).resolve().parents[2]
    packets = json.loads(Path(__file__).with_name("core-module-pins.json").read_text())
    by_name = {item["name"]: item for item in packets["modules"]}
    wanted = set()
    def include(name):
        if name in wanted:
            return
        for dependency in by_name[name]["imports_in_run"]:
            include(dependency)
        wanted.add(name)
    for name in args.module or by_name:
        include(name)
    environment = os.environ.copy()
    git = command(["git", "rev-parse", "HEAD"], root, environment)
    version = command([args.lean, "--version"], root, environment)
    if git["exit"] or version["exit"] or packets["lean_commit"] not in version["stdout"] or "4.33.1" not in version["stdout"]:
        raise SystemExit("The checkout or pinned Lean compiler could not be verified: " + str(version))
    receipt = args.receipt.resolve()
    receipt.parent.mkdir(parents=True, exist_ok=True)
    record = {"status": "RUNNING", "started": now(), "source_commit": git["stdout"].strip(),
              "compiler": version, "modules": []}
    write_record(receipt, record)
    if args.stream_modules:
        print("W67_START " + json.dumps({"source_commit": record["source_commit"], "compiler": version,
              "requested_modules": args.module, "modules_in_plan": len(wanted)}, separators=(",", ":")), flush=True)
    with tempfile.TemporaryDirectory() as scratch:
        build = Path(scratch).resolve()
        (build / "FleetHelpers").mkdir()
        environment["LEAN_PATH"] = str(build)
        record["LEAN_PATH"] = str(build)
        unavailable = set()
        for item in packets["modules"]:
            name = item["name"]
            if name not in wanted:
                continue
            relative = "FleetHelpers/" + name + ".lean"
            data = (root / relative).read_bytes()
            oid = hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
            if oid != item["blob"]:
                record.update(status="SOURCE_CHANGED", module=name, actual_blob=oid)
                write_record(receipt, record)
                raise SystemExit("Source pin mismatch at " + relative)
            module = {"name": name, "source": relative, "blob": oid, "started": now()}
            record["modules"].append(module)
            blocked = [dep for dep in item["imports_in_run"] if dep in unavailable]
            if blocked:
                unavailable.add(name)
                module.update(status="BLOCKED", blocked_by=blocked, finished=now())
                write_record(receipt, record)
                if args.stream_modules:
                    print("W67_BLOCKED " + json.dumps(module, separators=(",", ":")), flush=True)
                continue
            module["compile"] = command([args.lean, "-j1", "-DElab.async=false", "-o",
                str(build / ("FleetHelpers/" + name + ".olean")), relative], root, environment)
            if module["compile"]["exit"] == 0:
                audit = build / "AxiomAudit.lean"
                audit.write_text("prelude\nimport FleetHelpers." + name + "\n" +
                    "".join("#print axioms " + symbol + "\n" for symbol in item["audit"]))
                module["audit_source"] = audit.read_text()
                module["audit"] = command([args.lean, "-j1", "-DElab.async=false", str(audit)], root, environment)
                stdout = module["audit"]["stdout"]
                observed = set()
                for group in re.findall(r"depends on axioms:\s*\[([^\]]*)\]", stdout, re.S):
                    observed.update(x.strip() for x in group.split(",") if x.strip())
                module["axioms"] = sorted(observed)
                module["unexpected_axioms"] = sorted(observed.difference(packets["permitted_axioms"]))
                module["missing_audit_names"] = [s for s in item["audit"] if s not in stdout]
            module["finished"] = now()
            if args.stream_modules:
                print("W67_MODULE " + json.dumps(module, separators=(",", ":")), flush=True)
            if (module["compile"]["exit"] or module.get("audit", {}).get("exit", 1) or
                module.get("unexpected_axioms") or module.get("missing_audit_names") or
                "declaration uses 'sorry'" in module["compile"]["stdout"]):
                record["status"] = "FAILED"
                write_record(receipt, record)
                unavailable.add(name)
                if not args.keep_going:
                    raise SystemExit("Compiler or axiom audit failed for " + name)
            write_record(receipt, record)
    if unavailable:
        record.update(status="FAILED", unavailable_modules=sorted(unavailable), finished=now())
        write_record(receipt, record)
        raise SystemExit("Compiler or axiom checks incomplete for: " + ", ".join(sorted(unavailable)))
    record.update(status="VERIFIED", finished=now())
    write_record(receipt, record)


if __name__ == "__main__":
    main()