"""Validate the original integrated receipt and independently replay the final modules."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
from datetime import datetime, timezone

REQUIRED = {
    "WitegRow5849.root_excluded", "WitegUpper5849.excludes",
    "WitegHiddenSum.hidden_mass", "WitegEliminated5849.excludes",
    "WitegRegisteredStart.initial_state", "WitegRegisteredBalance.from_registered",
    "WitegRegisteredLive.initial", "WitegRegistered5849.excludes",
    "WitegRegistered5849.registered_case",
}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}

def require(condition, message):
    if not condition:
        raise ValueError(str(message))

def sha(data):
    return hashlib.sha256(data).hexdigest()

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--packet", type=Path, required=True)
    parser.add_argument("--work", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    packet, work, out = args.packet.resolve(), args.work.resolve(), args.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    inputs = json.loads((packet / "registered-5849-inputs.json").read_bytes())
    bindings = json.loads((packet / "source-bindings-ccd4.json").read_bytes())
    receipt_path = work / "receipts/registered-5849.json"
    receipt = json.loads(receipt_path.read_bytes())
    require(bindings["source_derivation_verified"] is True and bindings["unchanged_module_count"] == 303,
            "Missing exact packet derivation")
    require(bindings["candidate_commit"] == os.environ["GITHUB_SHA"], "Wrong source commit")
    require(bindings["changed_modules"] == ["WitegRegisteredBalance", "WitegRegisteredStart"],
            "Unexpected source replacements")
    require(inputs["archive_sha256"] == bindings["derived_archive_sha256"] ==
            receipt["source_archive_sha256"], "Mismatched archive binding")
    require(receipt.get("verified") is True and receipt.get("pure_only") is False, "Incomplete replay")
    require(receipt["baseline"] == inputs["upstream_commit"] and inputs["lean_commit"] in receipt["compiler"],
            "Wrong compiler or baseline")
    modules = receipt["modules"]
    require(len(modules) == 305 and [m["name"] for m in modules] == list(inputs["modules"]),
            "Wrong module set or order")
    for row in modules:
        name = row["name"]
        require(row["exit"] == 0, name)
        require(row["command"][1:] == ["-j1", "-DElab.async=false", "-DwarningAsError=true",
                "-o", name + ".olean", name + ".lean"], "Strict compiler command changed: " + name)
        require(row["source_sha256"] == inputs["modules"][name] ==
                sha((work / (name + ".lean")).read_bytes()), "Source changed: " + name)
        require(row["olean_sha256"] == sha((work / (name + ".olean")).read_bytes()),
                "Compiled object changed: " + name)
    audits = receipt["axioms"]
    require(REQUIRED <= set(audits), "Required named declarations missing")
    require(all(set(values) <= ALLOWED for values in audits.values()), "Disallowed axiom")
    require(set(audits["WitegRegistered5849.registered_case"]) <= ALLOWED, "Bad final declaration")
    # The archived runner recompiles all modules; independent replay is a separate executable.
    env = dict(os.environ)
    env["LEAN_PATH"] = str(work) + os.pathsep + env["LEAN_PATH"]
    env["LEAN_NUM_THREADS"] = "1"
    results = []
    suffix = [m["name"] for m in modules[-12:]]
    require(suffix[-1] == "WitegRegistered5849" and "WitegRegisteredLive" in suffix, "Missing tail")
    for name in suffix:
        command = ["leanchecker", "-v", name]
        start = datetime.now(timezone.utc).isoformat()
        p = subprocess.run(command, cwd=work, env=env, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        (out / (name + ".stdout")).write_bytes(p.stdout)
        (out / (name + ".stderr")).write_bytes(p.stderr)
        row = {"module": name, "command": command, "started": start,
               "finished": datetime.now(timezone.utc).isoformat(), "exit": p.returncode,
               "stdout_sha256": sha(p.stdout), "stderr_sha256": sha(p.stderr)}
        results.append(row)
        (out / "commands.json").write_text(json.dumps(results, indent=2) + "\n")
        print("CCD4_KERNEL_COMMAND " + json.dumps(row), flush=True)
        if p.returncode:
            print((p.stdout + p.stderr).decode("utf-8", errors="replace"), flush=True)
            raise RuntimeError("Independent kernel replay failed: " + name)
        require(p.stdout.decode().splitlines() == ["replaying " + name],
                "Missing exact module replay confirmation: " + name)
    final = {"session": "sess-20261210-0109-ccd4", "candidate_commit": bindings["candidate_commit"],
             "scope": "w = 5849 only", "source_archive_sha256": inputs["archive_sha256"],
             "original_archive_sha256": bindings["original_archive_sha256"],
             "unchanged_modules": 303, "strict_compilations": 305, "independent_kernel_replays": len(results),
             "kernel_modules": suffix, "named_kernel_markers": len(results), "verified_object_hashes": 305, "verified_source_hashes": 305,
             "named_audit_count": len(audits), "required_axioms": {n: audits[n] for n in sorted(REQUIRED)},
             "compiler": receipt["compiler"], "canonical": receipt["baseline"],
             "receipt_sha256": sha(receipt_path.read_bytes()), "accepted": True,
             "full_numeric_H3": False, "registered_root": False}
    (out / "accepted.json").write_text(json.dumps(final, indent=2) + "\n")
    print("CCD4_5849_ACCEPTED " + json.dumps(final), flush=True)

if __name__ == "__main__":
    main()
