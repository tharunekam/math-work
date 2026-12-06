"""Physically reconstruct and kernel-check the complete distance-two and distance-nine graph cases."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys

from check_explicit_pages import split_pages, stage as stage_explicit
from run_native_nine import run_command, write_json
from run_packed_benchmark import axiom_audit
from unrestricted_kernel import compile_stages, sha


def native_environment(worker, data, out, mathlib, lean_bin, manifest, names):
    env = dict(os.environ)
    env["PATH"] = str(lean_bin) + os.pathsep + env["PATH"]
    extension = ".exe" if os.name == "nt" else ""
    lean = lean_bin / ("lean" + extension)
    lake = lean_bin / ("lake" + extension)
    version = subprocess.check_output([lean, "--version"], env=env).decode().strip()
    mathlib_revision = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=mathlib).decode().strip()
    if manifest["compiler"] not in version or "4.33.1," not in version or manifest["mathlib"] != mathlib_revision:
        raise ValueError("Lean or Mathlib differs from the original pin")
    imports = set()
    for name in names:
        imports.update(re.findall(r"^import (Mathlib\.\S+)$", (data / (name + ".lean")).read_text(encoding="utf-8"), re.M))
    if not imports or run_command([lake, "exe", "cache", "get", *sorted(imports)], mathlib, out / "cache.log", 1800, env):
        raise ValueError("required native Mathlib cache missing")
    installed = subprocess.check_output([lake, "env", sys.executable, "-c", "import os;print(os.environ['LEAN_PATH'])"],
                                        env=env, cwd=mathlib).decode().strip()
    env["LEAN_PATH"] = str(data) + os.pathsep + installed
    write_json(out / "context.json", {"lean": version, "executable": str(lean), "mathlib": mathlib_revision,
               "worker": subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=worker).decode().strip(),
               "canonical": manifest["canonical"], "parent_blob": manifest["parent_blob"]})
    return env


def regenerate(worker, work, expected):
    distance = expected["distance"]
    explicit_manifest = worker / "checker/explicit-positions.json"
    if distance == 9:
        original = worker / "paired-nine/PairedNine.lean"
        explicit = worker / "explicit/ExplicitDistance9.lean"
    else:
        base = work / "regenerated"
        base.mkdir(parents=True, exist_ok=True)
        stage_explicit(worker, base, distance, json.loads(explicit_manifest.read_bytes()))
        original = base / "original" / f"PairedDistance{distance}.lean"
        explicit = base / f"ExplicitDistance{distance}.lean"
    target = work / f"PhysicalDistance{distance}.lean"
    command = ["node", worker / "search/physical_deletion_case.mjs", original, explicit,
               explicit_manifest, str(distance), target]
    result = subprocess.run(command, capture_output=True, check=True, timeout=1200)
    record = json.loads(result.stdout)
    if record["source_sha256"] != sha(target.read_bytes()) or record["bytes"] != expected["source_bytes"]:
        raise ValueError("emitted physical Lean file differs")
    for key in ("distance", "rows", "extensions", "witnesses", "source_sha256"):
        if record[key] != expected[key]:
            raise ValueError("physical graph witness replay differs at " + key)
    if target.read_bytes() != (worker / "physical-deletion" / target.name).read_bytes():
        raise ValueError("stored physical theorem differs")
    write_json(work / "receipts" / f"physical-case-{distance}.json",
               {"command": [str(arg) for arg in command], **record})
    return target.read_text(encoding="utf-8")


def main(worker, mathlib, work, lean_bin):
    data, out = work / "kernel", work / "receipts"
    data.mkdir(parents=True, exist_ok=True)
    out.mkdir(parents=True, exist_ok=True)
    cases = json.loads((worker / "checker/physical-deletion-cases.json").read_bytes())["cases"]
    manifest = json.loads((worker / "checker/physical-kernel.json").read_bytes())
    for name, item in manifest["inputs"].items():
        source = (worker / item["path"]).read_bytes()
        if sha(source) != item["sha256"] or re.search(rb"\b(?:sorry|admit|axiom)\b", source):
            raise ValueError("invalid graph module " + name)
        (data / (name + ".lean")).write_bytes(source)
    ordinary = [n for stage in manifest["stages"] for n in stage]
    if len(ordinary) != len(set(ordinary)) or set(ordinary) | {manifest["generated_pages_from"]} != set(manifest["inputs"]):
        raise ValueError("pinned source coverage differs")
    for distance in (9, 2):
        target = next(case for case in cases if case["distance"] == distance)
        source = regenerate(worker, work, target)
        if distance == 2:
            modules, regions = split_pages(source, distance, target,
                namespace="Erdos64BoundedCycles.PhysicalDistance2", prefix="PhysicalD2")
            for name, body in modules.items():
                (data / (name + ".lean")).write_bytes(body.encode())
            manifest["stages"].extend([["PhysicalD2Data"], regions, ["PhysicalD2Join"]])
            manifest["exports"]["PhysicalD2Join"] = ["Erdos64BoundedCycles.PhysicalDistance2.complete"]
    env = native_environment(worker, data, out, mathlib, lean_bin, manifest, ordinary)
    for group in manifest["stages"]:
        for record in compile_stages([group], data, out, env):
            name = record["module"]
            if name in manifest["exports"]:
                diagnostics = (out / (name + ".log")).read_text(encoding="utf-8")
                record["axioms"] = {decl: axiom_audit(diagnostics, decl) for decl in manifest["exports"][name]}
                write_json(out / (name + ".receipt.json"), record)
            print("W402_PHYSICAL_KERNEL " + json.dumps(record, sort_keys=True), flush=True)
    object_files = {p.name: sha(p.read_bytes()) for p in data.iterdir() if ".olean" in p.suffixes}
    write_json(out / "object-files.json", object_files)
    return 0


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for label in ("worker", "mathlib", "work", "lean_bin"):
        parser.add_argument(label, type=lambda raw: Path(raw).resolve())
    raise SystemExit(main(**vars(parser.parse_args())))
