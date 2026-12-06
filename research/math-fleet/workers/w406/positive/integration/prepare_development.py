"""Prepare a dependency-closed W406 native check for the original W114 development checker."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import shutil

from stage_registered import graph

WORKER = Path("research/math-fleet/workers/w114")
REQUEST = WORKER / "checker/development-request.json"
DEVELOPMENT = WORKER / "runs/20261205-erdos1052-43-certificate/development/JoinedW406"
CANONICAL = "ec29fba61b5d836a4e258fa08e5c201d185081fa"
ORIGINAL = "65636a5254d440b7e5af90fe02a3531c0cb5b653"
ID = re.compile(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*")
CORE = "MathFleet.W406.ZeroTransportCore"
API = "MathFleet.W406.ZeroTransport"
FULL = "MathFleet.W114.OriginalZeroThree"
OLD = "MathFleet.W406.PositiveForest"
OUTER = "MathFleet.W406.Repaired43.Transport"
INNER = "MathFleet.W406.Forest47.Root"
CUTS = "MathFleet.W406.Forest47.AllBoundaryCuts"
FINAL = "MathFleet.W406.AllBoundarySolution"
AUDIT = {
    CORE: ["MathFleet.W406.ZeroTransport.nodeTest_agrees", "MathFleet.W406.ZeroTransport.successors_agree",
           "MathFleet.W406.ZeroTransport.valid_to_original"],
    FULL: ["MathFleet.W114.OriginalZeroThree.derive_of_valid", "ClassifierAgreement.sameClassifier",
           "MathFleet.W406.PositiveNative.checkedCanonical"],
    API: ["MathFleet.W114.ZeroThree.derive_of_valid"],
    OLD: ["MathFleet.W406.PositiveForest.step", "MathFleet.W406.PositiveForest.terminal"],
    OUTER: ["MathFleet.W406.Repaired43.ReflectedOuter.finish43",
            "MathFleet.W406.Repaired43.witness_from_original47",
            "MathFleet.W406.Repaired43.registered_from_original47"],
    INNER: ["MathFleet.W406.Forest47.finish47"],
    CUTS: ["MathFleet.W406.Forest47.allBoundaryCuts"],
    FINAL: ["OMA.solution"],
}


def closure(sources, targets):
    seen = set()
    todo = list(targets)
    while todo:
        name = todo.pop()
        if name in seen:
            continue
        if name not in sources:
            raise ValueError("Requested module is absent from this source graph: " + name)
        seen.add(name)
        todo.extend(dep for dep in sources[name]["imports"] if dep.startswith("MathFleet."))
    return seen


def configure(root, evidence, targets):
    manifest = root / "boundary-source-manifest.json"
    if not manifest.exists():
        manifest = root / "registered-forest-source-manifest.json"
    recorded = json.loads(manifest.read_text())
    sources, order = graph(root)
    if recorded["sources"] != sources or recorded["compile_order"] != order:
        raise ValueError("A staged source or dependency changed since the assembly receipt")
    if FINAL in targets and not recorded.get("source_complete"):
        raise ValueError("The 4958-boundary assembly is incomplete")
    selected = closure(sources, targets)
    destination = evidence / DEVELOPMENT
    destination.mkdir(exist_ok=True, parents=True)
    modules = []
    for name in order:
        if name not in selected:
            continue
        if not ID.fullmatch(name):
            raise ValueError("Invalid module identifier " + name)
        relative = DEVELOPMENT / (name.replace(".", "_") + ".lean")
        source = root / sources[name]["path"]
        shutil.copyfile(source, evidence / relative)
        modules.append({"name": name, "path": relative.as_posix(), "axioms": AUDIT.get(name, [])})
    request = {"upstream_base": CANONICAL, "worker_origin": ORIGINAL, "modules": modules,
               "purpose": "Check the original registered W114 mathematical types on the isolated W406 source graph"}
    (evidence / REQUEST).write_text(json.dumps(request, indent=2) + "\n")
    receipt = {"source_manifest_sha256": hashlib.sha256(manifest.read_bytes()).hexdigest(),
               "source_manifest_path": str(manifest), "target_modules": targets,
               "selected_source_count": len(modules), "source_only": True,
               "canonical": CANONICAL, "original_w114": ORIGINAL,
               "source_sha256": {name: sources[name]["sha256"] for name in order if name in selected},
               "requested_axioms": {row["name"]: row["axioms"] for row in modules if row["axioms"]},
               "request_sha256": hashlib.sha256((evidence / REQUEST).read_bytes()).hexdigest(),
               "native_exit": None}
    return receipt


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("module_root", type=Path)
    parser.add_argument("original_w114", type=Path)
    parser.add_argument("receipt", type=Path)
    parser.add_argument("targets", nargs="+")
    args = parser.parse_args()
    record = configure(args.module_root, args.original_w114, args.targets)
    args.receipt.parent.mkdir(exist_ok=True, parents=True)
    args.receipt.write_text(json.dumps(record, indent=2) + "\n")
    print(json.dumps({"canonical": CANONICAL, "target_modules": args.targets,
                      "selected_source_count": record["selected_source_count"]}, indent=2))
