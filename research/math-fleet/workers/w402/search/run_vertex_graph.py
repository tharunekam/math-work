"""Compare the same finite Lean propositions with two exact graph validators on one runner."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess

from check_explicit_pages import stage as regenerate
from run_explicit_distances import digest
from run_native_nine import run_command, write_json
from run_packed_benchmark import axiom_audit, sample_at


def main(worker, work, mathlib, lean_bin):
    work.mkdir(parents=True, exist_ok=True)
    receipts = work / "receipts"
    receipts.mkdir(exist_ok=True)
    manifest = json.loads((worker / "checker/vertex-graph-benchmark.json").read_bytes())
    numerical = json.loads((worker / "checker/explicit-positions.json").read_bytes())
    sources = {}
    for row in manifest["inputs"]:
        distance = row["distance"]
        if "offset" in row:
            stage = work / ("regenerate" + str(distance))
            original, _ = regenerate(worker, stage, distance, numerical)
            source = sample_at(original, distance, row["offset"])
        else:
            source = (worker / f"explicit/ExplicitDistance{distance}.lean").read_bytes().decode()
        if digest(source.encode()) != row["sha256"]:
            raise ValueError("ground source changed: " + row["name"])
        sources[row["name"]] = source
    baseline = {name: (worker / ("explicit" if name == "ExplicitGraphCore" else "lean") /
                       (name + ".lean")).read_bytes().decode() for name in manifest["baseline"]}
    direct = dict(baseline)
    direct.update(SparseBits=(worker / "sparse-bits/SparseBits.lean").read_bytes().decode(),
                  VertexLists=(worker / "vertex-lists/VertexLists.lean").read_bytes().decode(),
                  ExplicitGraphCore=(worker / "vertex-lists/LinearGraphCore.lean").read_bytes().decode())
    direct["BitParallelReach"] = direct["BitParallelReach"].replace("import Init\n", "import SparseBits\n").replace(
        "(candidates-rest).log2", "W402.SparseBits.singletonIndex (candidates-rest)")
    direct["BitTriangle"] = direct["BitTriangle"].replace(
        "(mask-rest).log2", "W402.SparseBits.singletonIndex (mask-rest)")

    env = dict(os.environ)
    env["PATH"] = str(lean_bin) + os.pathsep + env["PATH"]
    suffix = ".exe" if os.name == "nt" else ""
    lean, lake = [lean_bin / (name + suffix) for name in ("lean", "lake")]
    version = subprocess.check_output([lean,"--version"],env=env).decode().strip()
    revision = subprocess.check_output(["git","rev-parse","HEAD"],cwd=mathlib).decode().strip()
    if "4.33.1," not in version or manifest["compiler"] not in version or manifest["mathlib"] != revision:
        raise ValueError("wrong compiler or Mathlib")
    context = {"compiler": version, "mathlib": revision,
               "worker": subprocess.check_output(["git","rev-parse","HEAD"],cwd=worker).decode().strip(),
               "ground_modules": manifest["inputs"], "official_verdict": False}
    write_json(receipts / "context.json", context)
    print("W402_VERTEX_CONTEXT " + json.dumps(context, sort_keys=True), flush=True)
    imports = re.findall(r"^import (Mathlib\.\S+)$", baseline["ExplicitGraphCore"], re.M)
    if not imports:
        raise ValueError("missing graph imports")
    if run_command([lake, "exe", "cache", "get", *imports], mathlib, receipts / "cache.log", 1800, env):
        return 1
    py = "python" if os.name == "nt" else "python3"
    path = subprocess.check_output([lake,"env",py,"-c","import os;print(os.environ['LEAN_PATH'])"],
                                   cwd=mathlib,env=env).decode().strip()
    exports = {
        "SparseBits": ["W402.SparseBits." + n for n in ("singletonIndex_eq_log2","positions_correct","allBits_sound")],
        "VertexLists": ["W402.VertexLists." + n for n in ("boundedFresh_spec","boundedFresh_eq","digit_pack","digit_at")],
        **{row["name"]: [row["theorem"]] for row in manifest["inputs"]},
    }
    summaries = {}
    for label, helpers in (("baseline",baseline),("direct",direct)):
        cwd = work / label
        cwd.mkdir(exist_ok=True)
        env["LEAN_PATH"] = str(cwd) + os.pathsep + path
        ordered = list(manifest[label]) + list(sources)
        summaries[label] = {}
        for name in ordered:
            raw = (helpers[name] if name in helpers else sources[name]).encode()
            checksum = digest(raw)
            if name in helpers and checksum != manifest[label][name]:
                raise ValueError(f"{label} helper changed: {name}")
            (cwd / (name + ".lean")).write_bytes(raw)
            log = receipts / (label + "-" + name + ".log")
            status = run_command([lean,"-j1","-o",name+".olean",name+".lean"],cwd,log,1200,env)
            result = {"label": label, "module": name, "source_sha256": checksum, "exit": status, "accepted": False,
                      "command": json.loads(log.with_suffix(".command.json").read_bytes())}
            if status == 0:
                try:
                    output = log.read_bytes().decode("utf-8", errors="replace")
                    if re.search(r"(?im)^.*?warning:", output):
                        raise ValueError("unexpected warning")
                    declarations = exports.get(name, [])
                    if label == "direct" and name == "ExplicitGraphCore":
                        declarations = ["Erdos64BoundedCycles.sparseCopy_sound","Erdos64BoundedCycles.quickRing_eq"]
                    result["axioms"] = {n: axiom_audit(output,n) for n in declarations}
                    result["olean_sha256"] = digest((cwd / (name+".olean")).read_bytes())
                    result["accepted"] = True
                except ValueError as error:
                    result["audit_error"] = str(error)
            write_json(log.with_suffix(".receipt.json"), result)
            summaries[label][name] = result
            print("W402_VERTEX_RESULT " + json.dumps(result,sort_keys=True), flush=True)
            if not result["accepted"]:
                break
    write_json(receipts / "results.json", summaries)
    return 0 if all(group.get("Distance9Complete",{}).get("accepted") for group in summaries.values()) else 1


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("worker","work","mathlib","lean_bin"):
        parser.add_argument(name,type=Path)
    args = parser.parse_args()
    raise SystemExit(main(args.worker.resolve(),args.work.resolve(),args.mathlib.resolve(),args.lean_bin.resolve()))
