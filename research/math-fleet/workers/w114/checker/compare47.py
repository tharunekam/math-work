"""Compare the same real W114 cuts on one pinned Lean runner after the baseline compiles."""
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import subprocess

WORKER = Path("research/math-fleet/workers/w114")
DIRECTORY = WORKER / "runs/20261205-erdos1052-43-certificate"
VARIANTS = {"baseline", "price-hint", "aligned", "combined", "step-three", "step-three-hint", "step-three-hint-aligned"}
IMPORT = re.compile(r"^import MathFleet\.W114\.(\w+)\s*$", re.M)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def compare(work, variants):
    if not variants or variants[0] != "baseline" or len(variants) != len(set(variants)) or not set(variants) <= VARIANTS:
        raise ValueError("Specify a baseline followed by distinct known W114 variants")
    formal = work / "formal"
    results = work / "results"
    evidence = work / "evidence"
    origin = evidence / DIRECTORY / "development"
    numerical = evidence / DIRECTORY / "numerical"
    receipt = json.loads((results / "development-receipt.json").read_text())
    endpoint = receipt["modules"][-1]["name"].split(".")[-1]
    cases = {
        "Branch47Benchmark": ([0, 19], [847, 471], [
            "MathFleet.W114.Branch47Upper.benchmark_0", "MathFleet.W114.Branch47Upper.benchmark_19"]),
        "ZeroCutKernel": ([0], [847], ["MathFleet.W114.ZeroCutKernel.firstCut_valid"]),
    }
    cuts, local_rows, guards = cases[endpoint]
    assert receipt["modules"][-1]["checked_declarations"] == guards
    by_name = {m["name"].split(".")[-1]: m for m in receipt["modules"]}
    original = {name: (origin / (name+".lean")).read_text() for name in by_name}
    for name, data in original.items():
        assert digest(data.encode()) == by_name[name]["sha256"]
    affected = {"ZeroThree", "CompactPrices", "DegreeCutoff", "Stream47"}
    for name, data in original.items():
        if affected.intersection(IMPORT.findall(data)):
            affected.add(name)
    assert endpoint in affected
    patch_hint = runpy.run_path(str(numerical / "47-price-hint-apply.py"))["patchfiles"]
    patch_alignment = runpy.run_path(str(numerical / "47-align-apply.py"))["patch"]
    step_three = runpy.run_path(str(numerical / "47-step-three-apply.py"))["build"]
    provenance = {n: digest((numerical / n).read_bytes()) for n in
                  ["47-price-hint-apply.py", "47-price-hint.lean", "47-align-apply.py", "47-step-three-apply.py"]}
    runs = {}
    output = results / "price-path-comparison.json"
    def save():
        meta = {"worker_commit": os.environ["GITHUB_SHA"], "run": os.environ["GITHUB_RUN_ID"],
                "canonical": receipt["canonical"], "formal_conjectures": receipt["formal_conjectures"],
                "lean": receipt["lean"], "patch_sha256": provenance, "cuts": cuts,
                "local_rows": local_rows, "guard_declarations": guards, "runs": runs}
        output.write_text(json.dumps(meta, sort_keys=True, indent=2)+"\n")
    def measured(label, args):
        timefile = results / (label+".time")
        with (results / (label+".stdout")).open("wb") as out, (results / (label+".stderr")).open("wb") as err:
            proc = subprocess.run(["/usr/bin/time", "-o", str(timefile), "-f", "%e %U %S %M", *args],
                                  cwd=formal, stdout=out, stderr=err)
        raw = timefile.read_text().strip().splitlines()[-1].split()
        return {"args": args, "exit": proc.returncode, "wall_s": float(raw[0]), "user_s": float(raw[1]),
                "system_s": float(raw[2]), "peak_rss_kib": int(raw[3])}
    for variant in variants:
        changed = dict(original)
        if variant.startswith("step-three"):
            changed.update(step_three(origin, numerical / "47-price-hint.lean", "hint" in variant))
        elif variant in {"price-hint", "combined"}:
            changed.update(patch_hint(origin, numerical / "47-price-hint.lean"))
        if variant in {"aligned", "combined", "step-three-hint-aligned"}:
            changed["ZeroThree"] = patch_alignment(changed["ZeroThree"])
        record = {"modules": {}, "modified_sources": {}}
        runs[variant] = record
        for name, source in changed.items():
            if variant == "baseline" and name != endpoint:
                continue
            if name not in affected:
                assert source == original[name]
                continue
            path = formal / "MathFleet/W114" / (name+".lean")
            obj = formal / ".lake/build/lib/lean/MathFleet/W114" / (name+".olean")
            path.write_text(source)
            if source != original[name]:
                record["modified_sources"][name] = digest(source.encode())
            obj.unlink(missing_ok=True)
            label = "comparison-"+variant+"-"+name
            result = measured(label, ["lake", "env", "lean", "-DwarningAsError=true", "-o", str(obj), str(path)])
            record["modules"][name] = result
            save()
            if result["exit"] != 0:
                record["failed_module"] = name
                break
        else:
            # Re-run the public declaration guards against this variant's freshly built object.
            ax = formal / ("W114Axioms"+str(len(by_name)-1)+".lean")
            guard = measured("comparison-"+variant+"-axioms", ["lake", "env", "lean", str(ax)])
            output_text = (results / ("comparison-"+variant+"-axioms.stdout")).read_text()
            for theorem in guards:
                match = re.search(re.escape("'"+theorem+"'")+r" (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", output_text)
                if not match or (match[1] and set(x.strip() for x in match[1].split(",")) - {"Classical.choice","Quot.sound","propext"}):
                    guard["unexpected_axioms"] = True
            record["axioms"] = guard
            record["ok"] = guard["exit"] == 0 and not guard.get("unexpected_axioms")
        save()
    if not all(record.get("ok") for record in runs.values()):
        raise RuntimeError("A W114 comparison failed. See price-path-comparison.json and the indexed compiler streams.")


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("workspace", type=Path)
    parser.add_argument("variants", nargs="+")
    args = parser.parse_args()
    compare(args.workspace.resolve(), args.variants)
