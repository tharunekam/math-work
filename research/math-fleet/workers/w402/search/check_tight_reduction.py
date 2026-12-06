"""Check both spanning reductions and their finite-component hypotheses in pinned Lean."""
import argparse
import json
from pathlib import Path
import re

from check_physical_cases import native_environment
from run_native_nine import write_json
from run_packed_benchmark import axiom_audit
from unrestricted_kernel import compile_stages, environment, sha


def main(worker, mathlib, work, manifest_name='tight-reduction.json', native_bin=None):
    if manifest_name not in ('tight-reduction.json', 'growth-kernel-pilot.json', 'partial-order-kernel.json', 'matrix-growth-kernel.json'):
        raise ValueError('unknown graph kernel manifest')
    data, out = work / "kernel", work / "receipts"
    data.mkdir(parents=True, exist_ok=True)
    out.mkdir(parents=True, exist_ok=True)
    manifest = json.loads((worker / "checker" / manifest_name).read_bytes())
    names = [name for stage in manifest["stages"] for name in stage]
    if set(names) != set(manifest["inputs"]) or len(set(names)) != len(names):
        raise ValueError("invalid structural module schedule")
    for name in names:
        item = manifest["inputs"][name]
        source = (worker / item["path"]).read_bytes()
        if sha(source) != item["sha256"] or re.search(rb"\b(?:sorry|admit|axiom)\b", source):
            raise ValueError("invalid structural theorem source " + name)
        (data / (name + ".lean")).write_bytes(source)
    context = dict(manifest, rows=0)
    if native_bin is None:
        env = environment(worker, mathlib, work, data, out, context, {"base": names})
    else:
        env = native_environment(worker, data, out, mathlib, native_bin, context, names)
    for stage in manifest["stages"]:
        records = compile_stages([stage], data, out, env)
        for record in records:
            name = record["module"]
            report = {}
            if name in manifest["exports"]:
                diagnostics = (out / (name + ".log")).read_text(encoding="utf-8")
                report = {decl: axiom_audit(diagnostics, decl) for decl in manifest["exports"][name]}
                record["axioms"] = report
                write_json(out / (name + ".receipt.json"), record)
            print("W402_TIGHT_KERNEL " + json.dumps(record, sort_keys=True), flush=True)
    return 0


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    for label in ["worker", "mathlib", "work"]:
        parser.add_argument(label, type=lambda raw: Path(raw).resolve())
    parser.add_argument("--manifest-name", default="tight-reduction.json")
    parser.add_argument("--native-bin", type=lambda raw: Path(raw).resolve())
    raise SystemExit(main(**vars(parser.parse_args())))
