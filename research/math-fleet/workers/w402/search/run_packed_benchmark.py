"""Compare exact graph table lookups and check the complete packed distance-nine theorem."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import time

from packed_tables import pack_tables
from paired_distance import prepare
from run_native_nine import run_command, write_json


def sample_at(source, distance, offset):
    marker = ("\nset_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n"
              "private theorem page0")
    first = source.index(marker)
    namespace = "Erdos64BoundedCycles.LocalDistance" + str(distance)
    return (
        source[:first] + "\n\nset_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n"
        + f"theorem sampleBlock : Segment {offset} 16 := by decide +kernel\n\n"
        + "end " + namespace + "\n\n#print axioms " + namespace + ".sampleBlock\n"
    )


def axiom_audit(log, name):
    pattern = ("'" + re.escape(name) +
               r"' (?:depends on axioms:\s*\[([^\]]*)\]|(does not depend on any axioms))")
    matches = re.findall(pattern, log)
    if len(matches) != 1:
        raise ValueError("missing exact theorem axiom audit: " + name)
    axioms = [word.strip() for word in matches[0][0].split(",") if word.strip()]
    if set(axioms) - {"propext", "Classical.choice", "Quot.sound"}:
        raise ValueError("unexpected kernel assumption")
    return axioms


def main(worker, replay, mathlib, lean_bin):
    receipts = replay / "receipts"
    receipts.mkdir(parents=True, exist_ok=True)
    manifest = json.loads((worker / "checker/packed-benchmark.json").read_bytes())
    prepare(worker, replay, 2)
    original = (replay / "PairedDistance2.lean").read_text(encoding="utf-8")
    packed, _ = pack_tables(original)
    nine_source = (worker / "paired-nine/PairedNine.lean").read_bytes()
    if hashlib.sha256(nine_source).hexdigest() != "7d26378a9209131278ec88f36f1c1907935db407a0f52f0862e3af5e908a6ffa":
        raise ValueError("accepted original distance-nine source changed")
    nine, _ = pack_tables(nine_source.decode("utf-8"))
    sources = {
        "OriginalLookupSample": sample_at(original, 2, manifest["offset"]),
        "PackedLookupSample": sample_at(packed, 2, manifest["offset"]),
        "PairedNinePacked": nine,
    }
    core = replay / "PairedCore.lean"
    if hashlib.sha256(core.read_bytes()).hexdigest() != manifest["core_sha256"]:
        raise ValueError("accepted generic kernel source changed")
    for entry in manifest["modules"]:
        raw = sources[entry["module"]].encode()
        if len(raw) != entry["bytes"] or hashlib.sha256(raw).hexdigest() != entry["sha256"]:
            raise ValueError("benchmark input digest mismatch: " + entry["module"])
        (replay / (entry["module"] + ".lean")).write_bytes(raw)
    write_json(receipts / "benchmark-inputs.json", manifest)

    suffix = ".exe" if os.name == "nt" else ""
    lean = lean_bin / ("lean" + suffix)
    lake = lean_bin / ("lake" + suffix)
    environment = dict(os.environ)
    environment["PATH"] = str(lean_bin) + os.pathsep + environment["PATH"]
    version = subprocess.check_output([lean, "--version"], env=environment).decode()
    if "version 4.33.1," not in version or "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" not in version:
        raise ValueError("unexpected native Lean compiler")
    revision = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=mathlib).decode().strip()
    if revision != "0df444a360eaa60ab8c11dca51a86af692955474":
        raise ValueError("unexpected Mathlib revision")
    context = {
        "worker_commit": subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=worker).decode().strip(),
        "lean_version": version,
        "mathlib_commit": revision,
        "whole_bounded_graph_proof": False,
    }
    write_json(receipts / "benchmark-context.json", context)
    print("W402_PACKED_CONTEXT " + json.dumps(context, sort_keys=True), flush=True)
    imports = re.findall(r"^import (Mathlib\.\S+)$", core.read_text(encoding="utf-8"), re.M)
    if not imports:
        raise ValueError("missing graph kernel imports")
    status = run_command([lake, "exe", "cache", "get", *imports], mathlib,
                         receipts / "cache.log", 1800, environment)
    if status:
        return status
    python = "python" if os.name == "nt" else "python3"
    lean_path = subprocess.check_output(
        [lake, "env", python, "-c", "import os; print(os.environ['LEAN_PATH'])"],
        cwd=mathlib, env=environment).decode().strip()
    environment["LEAN_PATH"] = str(replay) + os.pathsep + lean_path
    status = run_command([lean, "-j1", "-o", "PairedCore.olean", "PairedCore.lean"],
                         replay, receipts / "PairedCore.log", 1800, environment)
    if status:
        return status

    results = []
    for entry in manifest["modules"]:
        module = entry["module"]
        log = receipts / (module + ".log")
        started = time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())
        status = run_command([lean, "-j1", "-o", module + ".olean", module + ".lean"],
                             replay, log, entry["timeout_seconds"], environment)
        result = {
            **entry, "started_utc": started, "exit": status,
            "command_receipt": json.loads(log.with_suffix(".command.json").read_bytes()),
            "accepted": False,
        }
        if status == 0:
            try:
                result["axioms"] = axiom_audit(log.read_text(encoding="utf-8"), entry["theorem"])
                result["olean_sha256"] = hashlib.sha256(
                    (replay / (module + ".olean")).read_bytes()).hexdigest()
                result["accepted"] = True
            except ValueError as error:
                result["audit_error"] = str(error)
        results.append(result)
        write_json(receipts / (module + ".receipt.json"), result)
        print("W402_PACKED_RESULT " + json.dumps(result, sort_keys=True), flush=True)
    write_json(receipts / "benchmark-results.json", {"context": context, "modules": results})
    return 0 if all(result["accepted"] for result in results) else 1


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("worker", type=Path)
    parser.add_argument("replay", type=Path)
    parser.add_argument("mathlib", type=Path)
    parser.add_argument("lean_bin", type=Path)
    args = parser.parse_args()
    raise SystemExit(main(args.worker.resolve(), args.replay.resolve(),
                          args.mathlib.resolve(), args.lean_bin.resolve()))
