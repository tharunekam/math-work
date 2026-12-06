"""Kernel-check the complete three-edge-distance case with the growing-graph and trail verifiers."""
import argparse
import json
from pathlib import Path
import subprocess

from check_capacity_cohort import check_source
from check_explicit_pages import split_pages, stage
from check_physical_cases import native_environment
from run_native_nine import write_json
from run_packed_benchmark import axiom_audit
from unrestricted_kernel import compile_stages, sha


def replace_once(text, old, new):
    if text.count(old) != 1:
        raise ValueError("the archived proof interface changed")
    return text.replace(old, new, 1)


def construct(worker, work, spec):
    generation = work / "generation"
    generation.mkdir(parents=True, exist_ok=True)
    positions = worker / "checker/explicit-positions.json"
    stage(worker, generation, 3, json.loads(positions.read_bytes()))
    proof = generation / "GrowthDistance3.lean"
    command = ["node", worker / "search/physical_growth_case.mjs",
               generation / "original/PairedDistance3.lean", generation / "ExplicitDistance3.lean",
               positions, "3", proof]
    replay = subprocess.run(command, capture_output=True, timeout=1800, check=True)
    (work / "receipts/physical-graph-replay.json").write_bytes(replay.stdout)
    census = json.loads(replay.stdout)
    original = spec["original"]
    for key in ("distance", "rows", "extensions", "fuel", "database_rows", "program_roots",
                "checked_nodes", "witnesses"):
        if census[key] != original[key]:
            raise ValueError("the finite graph census differs in " + key)
    raw = proof.read_bytes()
    if sha(raw) != original["sha256"] or raw != (worker / original["path"]).read_bytes():
        raise ValueError("the reconstructed distance-three source differs")
    new = replace_once(raw.decode("utf-8"), "import GrowthSearch\n",
                       "import GrowthSearch\nimport GrowthTrailRows\n")
    new = replace_once(new, " := enhancedPairedRow (growthGuard", " := growthTrailRow (growthGuard")
    old = ("  apply enhancedMaskedRow_sound (growthGuard programs growthWord 11 21) db mask witness encoded 3 21 i\n"
           "  apply enhancedPairedRow_sound (growthGuard programs growthWord 11 21) db mask witness 3 21 i (rowActions i) rfl (fun _ => rfl)")
    replacement = ("  apply growthTrailRow_sound (growthGuard programs growthWord 11 21) db mask witness encoded "
                   "3 21 i (rowActions i) rfl (fun _ => rfl)")
    new = replace_once(new, old, replacement)
    payload = new.encode()
    if sha(payload) != spec["target"]["source_sha256"] or len(payload) != spec["target"]["bytes"]:
        raise ValueError("the transformed complete source differs")
    (generation / "GrowthTrailThree.lean").write_bytes(payload)
    return new


def main(worker, mathlib, work, lean_bin):
    data, receipts = work / "kernel", work / "receipts"
    data.mkdir(parents=True, exist_ok=True)
    receipts.mkdir(parents=True, exist_ok=True)
    spec = json.loads((worker / "checker/three-growth.json").read_bytes())
    pinned = json.loads((worker / "checker/partial-order-kernel.json").read_bytes())
    common = []
    for group in pinned["stages"]:
        common.append(group)
        if "GrowthSearch" in group:
            break
    if common[-1] != ["GrowthSearch"]:
        raise ValueError("the growth semantics dependency group changed")
    inputs = {n: pinned["inputs"][n] for group in common for n in group}
    for support in spec["support"]:
        inputs[support["module"]] = support
    for name, rec in inputs.items():
        raw = (worker / rec["path"]).read_bytes()
        if sha(raw) != rec["sha256"]:
            raise ValueError("the registered input differs: " + name)
        check_source(raw)
        (data / (name + ".lean")).write_bytes(raw)
    source = construct(worker, work, spec)
    modules, pages = split_pages(source, 3, spec["target"],
        namespace="Erdos64BoundedCycles.GrowthDistance3", prefix="GrowthD3")
    ground = [["GrowthD3Data"], pages, ["GrowthD3Join"]]
    for name, text in modules.items():
        check_source(text.encode())
        (data / (name + ".lean")).write_bytes(text.encode())
    env = native_environment(worker, data, receipts, mathlib, lean_bin, pinned, list(inputs))
    extra = [["SparseBits", "VertexLists"], ["MovingEdgeCopies", "FusedRings"],
             ["MovingRows"], ["TrailRows"], ["GrowthTrailRows"]]
    exports = {
        "GrowthTrailRows": ["Erdos64BoundedCycles.growthTrailRow_sound"],
        "GrowthD3Join": [spec["target"]["module"]],
    }
    for group in common + extra + ground:
        for record in compile_stages([group], data, receipts, env):
            name = record["module"]
            if name in exports:
                log = (receipts / (name + ".log")).read_text(encoding="utf-8")
                record["axioms"] = {decl: axiom_audit(log, decl) for decl in exports[name]}
                write_json(receipts / (name + ".receipt.json"), record)
            print("W402_GROWTH_TRAIL " + json.dumps(record, sort_keys=True), flush=True)
    objects = {f.name: sha(f.read_bytes()) for f in data.iterdir()
               if f.suffix in (".olean", ".private", ".server", ".ir", ".ilean")}
    write_json(receipts / "object-files.json", objects)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for label in ("worker", "mathlib", "work", "lean_bin"):
        parser.add_argument(label, type=lambda raw: Path(raw).resolve())
    main(**vars(parser.parse_args()))
