"""Compare two exact graph-word layouts with the ordinary pinned Lean kernel."""
import argparse
import json
from pathlib import Path
import subprocess

from check_physical_cases import native_environment
from run_native_nine import write_json
from run_packed_benchmark import axiom_audit
from unrestricted_kernel import compile_stages, sha


def probe(source, distance, rows):
    name = f"Erdos64BoundedCycles.LocalDistance{distance}"
    first = source.index("namespace " + name + "\n")
    last = source.index("end " + name + "\n", first)
    scope = source[first:last]
    if distance == 9:
        return ("import ExplicitGraphCore\n\n" + scope + "end " + name + "\n\n#print axioms " +
                name + ".complete\n", [name + ".complete"], rows)
    start = scope.index("set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\nprivate theorem page0")
    parts = ["import ExplicitGraphCore\n\n" + scope[:start]]
    names = []
    for label, offset in [("first", 0), ("middle", (rows//32)*16), ("last", rows-16)]:
        declaration = "probe_" + label
        names.append(name + "." + declaration)
        parts.append("set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n" +
                     f"theorem {declaration} : Segment {offset} 16 := by decide +kernel\n\n")
    parts.append("end " + name + "\n\n" + "".join("#print axioms " + n + "\n" for n in names))
    return "".join(parts), names, 48


def main(worker, mathlib, work, lean_bin):
    data, receipts = work / "kernel", work / "receipts"
    data.mkdir(parents=True, exist_ok=True)
    receipts.mkdir(parents=True, exist_ok=True)
    first = json.loads((worker / "checker/verified-stock-packet.json").read_bytes())
    second = json.loads((worker / "checker/paged-verified-words.json").read_bytes())
    old_hashes = json.loads((worker / "checker/explicit-positions.json").read_bytes())
    native = json.loads((worker / "checker/physical-kernel.json").read_bytes())
    variants = [("Contiguous", first), ("Paged", second)]
    generated = work / "generation"
    cmd = ["node", worker / "search/page_verified_words.mjs", worker, generated]
    stage = subprocess.run(cmd, capture_output=True, timeout=300)
    (receipts / "word-replay.json").write_bytes(stage.stdout)
    (receipts / "word-replay.stderr.log").write_bytes(stage.stderr)
    stage.check_returncode()
    if json.loads(stage.stdout)["rows"] != 71134:
        raise ValueError("incomplete graph-word replay")
    common = ["BitParallelReach", "BitTriangle", "ExplicitGraphCore"]
    hashes = {**old_hashes["compiled_graph_helper_sources"], "ExplicitGraphCore": old_hashes["explicit_generic_source_sha256"]}
    for name in common:
        folder = "explicit" if name == "ExplicitGraphCore" else "lean"
        raw = (worker / folder / (name + ".lean")).read_bytes()
        if sha(raw) != hashes[name]:
            raise ValueError("original common graph semantics changed")
        (data / (name + ".lean")).write_bytes(raw)
    env = native_environment(worker, data, receipts, mathlib, lean_bin, native, common)
    compile_stages([[n] for n in common], data, receipts, env)
    summary = []
    for distance in [9, 2, 4, 3, 5, 6, 7, 8]:
        index = min(distance, 6)
        rows = next(v["rows"] for v in first["inputs"] if v["distance"] == distance)
        # Alternate the order to avoid always timing one variant with a cold CPU cache.
        for label, spec in variants[::1 if distance % 2 else -1]:
            f = spec["files"][index]
            canonical = worker / f["source"] if label == "Contiguous" else generated / f["path"]
            raw = canonical.read_bytes()
            if len(raw) != f["bytes"] or sha(raw) != f["sha256"]:
                raise ValueError("canonical source identity differs")
            text, decls, count = probe(raw.decode("utf-8"), distance, rows)
            module = f"{label}Probe{distance}"
            (data / (module + ".lean")).write_bytes(text.encode())
            result, = compile_stages([[module]], data, receipts, env)
            log = (receipts / (module + ".log")).read_bytes().decode("utf-8")
            row = {"distance": distance, "layout": label, "rows": count, "complete_distance": distance == 9,
                   "canonical_file": f["path"], "canonical_sha256": f["sha256"],
                   "probe_sha256": result["source_sha256"], "command": result["command"],
                   "objects": result["objects"], "axioms": {n: axiom_audit(log, n) for n in decls}}
            summary.append(row)
            write_json(receipts / "paired-layout-results.json", summary)
            print("W402_VERIFIED_LAYOUT " + json.dumps(row, sort_keys=True), flush=True)
    if len(summary) != 16 or sum(r["rows"] for r in summary) != 2*(7*48+251):
        raise ValueError("incomplete layout comparison")
    return 0


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ["worker", "mathlib", "work", "lean_bin"]:
        parser.add_argument(name, type=lambda arg: Path(arg).resolve())
    raise SystemExit(main(**vars(parser.parse_args())))
