"""Compile the ordinary-kernel triangular graph matrix and its exact finite assertions."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

from run_native_nine import run_command, write_json
from run_packed_benchmark import axiom_audit


def run(worker, output, lean_bin):
    output.mkdir(parents=True, exist_ok=True)
    manifest = json.loads((worker / "checker/bit-triangle.json").read_bytes())
    bit_search = json.loads((worker / "checker/bit-search.json").read_bytes())
    env = dict(os.environ)
    env["LEAN_PATH"] = str(output)
    env["PATH"] = str(lean_bin) + os.pathsep + env["PATH"]
    lean = lean_bin / ("lean.exe" if os.name == "nt" else "lean")
    version = subprocess.check_output([lean, "--version"], env=env).decode()
    if "4.33.1," not in version or "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" not in version:
        raise ValueError("unexpected compiler")
    context = {"compiler": version, "worker": subprocess.check_output(
        ["git", "rev-parse", "HEAD"], cwd=worker).decode().strip(), "full_graph_theorem": False}
    write_json(output / "context.json", context)
    digests = {"BitParallelReach": bit_search["modules"]["BitParallelReach"]["sha256"], **manifest["lean_sources"]}
    for module, digest in digests.items():
        raw = (worker / "lean" / (module + ".lean")).read_bytes()
        if hashlib.sha256(raw).hexdigest() != digest:
            raise ValueError("source digest changed: " + module)
        (output / (module + ".lean")).write_bytes(raw)
        log = output / (module + ".log")
        status = run_command([lean, "-j1", "-o", module + ".olean", module + ".lean"],
                             output, log, 300, env)
        result = {"module": module, "source_sha256": digest, "exit": status, "accepted": False,
                  "command": json.loads(log.with_suffix(".command.json").read_bytes())}
        if status == 0:
            content = log.read_bytes().decode("utf-8", errors="replace")
            if re.search(r"(?im)^.*?warning:", content):
                raise ValueError("kernel emitted a warning")
            result["olean_sha256"] = hashlib.sha256((output / (module + ".olean")).read_bytes()).hexdigest()
            declarations = ["W402.BitTriangle.each_edge_position", "W402.BitTriangle.complete_graph_positions"] if module == "BitTriangleSmoke" else []
            result["axioms"] = {name: axiom_audit(content, name) for name in declarations}
            result["accepted"] = True
        write_json(output / (module + ".receipt.json"), result)
        print("W402_TRIANGLE_KERNEL " + json.dumps(result, sort_keys=True), flush=True)
        if not result["accepted"]:
            return status or 1
    return 0


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("worker", "output", "lean_bin"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    raise SystemExit(run(args.worker.resolve(), args.output.resolve(), args.lean_bin.resolve()))
