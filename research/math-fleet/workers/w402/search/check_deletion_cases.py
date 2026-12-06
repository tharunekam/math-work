"""Rebuild the two deletion-pruned closures and prove their soundness with pinned Lean."""
import argparse
import json
from pathlib import Path
import re
import subprocess

from check_explicit_pages import split_pages, stage as stage_explicit
from run_native_nine import write_json
from run_packed_benchmark import axiom_audit
from unrestricted_kernel import compile_stages, environment, sha


def generate_case(worker, work, metadata, distance):
    case = next(row for row in metadata["cases"] if row["distance"] == distance)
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
    target = work / f"DeletionDistance{distance}.lean"
    command = ["node", worker / "search/render_deletion_case.mjs", original, explicit,
               explicit_manifest, str(distance), target]
    result = subprocess.run(command, check=True, capture_output=True, timeout=1200)
    reproduced = json.loads(result.stdout)
    if any(reproduced[k] != case[k] for k in ("distance", "rows", "original_rows", "extensions",
                                               "retained_references", "guards")):
        raise ValueError("finite case has changed")
    if sha(target.read_bytes()) != case["source_sha256"] or target.stat().st_size != case["source_bytes"]:
        raise ValueError("generated Lean source has changed")
    if distance == 9 and target.read_bytes() != (worker / "placement-deletion" / target.name).read_bytes():
        raise ValueError("distance-nine source differs from its committed kernel candidate")
    write_json(work / "receipts" / f"deletion-case-{distance}.json",
               {"command": [str(x) for x in command], **reproduced})
    return case, target.read_text(encoding="utf-8")


def main(worker, mathlib, work):
    data, out = work / "kernel", work / "receipts"
    data.mkdir(parents=True, exist_ok=True)
    out.mkdir(parents=True, exist_ok=True)
    metadata = json.loads((worker / "checker/deletion-cases.json").read_bytes())
    manifest = json.loads((worker / "checker/deletion-kernel.json").read_bytes())
    for name, item in manifest["inputs"].items():
        source = (worker / item["path"]).read_bytes()
        if sha(source) != item["sha256"] or re.search(rb"\b(?:sorry|admit|axiom)\b", source):
            raise ValueError("invalid graph source " + name)
        (data / (name + ".lean")).write_bytes(source)
    names = [name for stage in manifest["stages"] for name in stage]
    if set(names) != set(manifest["inputs"]) or len(names) != len(set(names)):
        raise ValueError("structural module coverage differs")
    for distance in (9, 2):
        case, source = generate_case(worker, work, metadata, distance)
        if distance == 2:
            modules, pages = split_pages(source, distance, case,
                namespace="Erdos64BoundedCycles.DeletionDistance2", prefix="DeletionD2")
            for name, text in modules.items():
                (data / (name + ".lean")).write_bytes(text.encode())
            manifest["stages"].extend([["DeletionD2Data"], pages, ["DeletionD2Join"]])
            manifest["exports"]["DeletionD2Join"] = ["Erdos64BoundedCycles.DeletionDistance2.complete"]
    context = dict(manifest, rows=sum(case["rows"] for case in metadata["cases"]))
    env = environment(worker, mathlib, work, data, out, context, {"base": names})
    for stage in manifest["stages"]:
        for record in compile_stages([stage], data, out, env):
            name = record["module"]
            if name in manifest["exports"]:
                raw = (out / (name + ".log")).read_text(encoding="utf-8")
                record["axioms"] = {decl: axiom_audit(raw, decl) for decl in manifest["exports"][name]}
                write_json(out / (name + ".receipt.json"), record)
            print("W402_DELETION_KERNEL " + json.dumps(record, sort_keys=True), flush=True)
    return 0


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for label in ("worker", "mathlib", "work"):
        parser.add_argument(label, type=lambda raw: Path(raw).resolve())
    raise SystemExit(main(**vars(parser.parse_args())))
