"""Install the verified historical row oleans into W114's canonical development check.

Run after build_forest_facts.py succeeds. The command takes the extracted native
package and its independently committed receipt. An original W114 checkout, a
pinned formal-conjectures checkout and the standard OMA submission checkout
retain the exact layout expected by W114's run_development.py. All 3,972
Derives proof terms are compiled from source by that checker.
"""
import argparse
import hashlib
import json
import importlib.util
import os
from pathlib import Path
import shutil
import tempfile

from audit_graph import ZERO, ZERO_BLOB, records
from prepare import RUN, prepare
from prepare_packed import append_request as append_packed_request
from render_positive_forest import DIRECTORY
from stage_forest import SOURCE

W406 = "MathFleet.W406."
W114 = "MathFleet.W114."
DEV = RUN / "development"
REQUEST = Path("research/math-fleet/workers/w114/checker/development-request.json")

def hash_file(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def read_json(path):
    return json.loads(path.read_text())

def verify(package, published):
    results, modules = package / "results", package / "modules"
    receipt = read_json(results / "native-package.json")
    external = read_json(published)
    if external.get("artifact_id", 0) <= 0 or len(external.get("artifact_sha256", "").removeprefix("sha256:")) != 64:
        raise ValueError("expected the independently committed GitHub native package receipt")
    expected = {k: v for k, v in external.items() if k not in {"artifact_id", "artifact_sha256"}}
    if expected != receipt:
        raise ValueError("package receipt and published original disagree")
    manifest = read_json(SOURCE / "receipts/forest47-postorder-sources.json")
    if receipt["counts"] != manifest["counts"] or read_json(results / "generated.json") != manifest:
        raise ValueError("unexpected original W114 inventory or generated proof graph")
    hashes = {**manifest["source_sha256"], **receipt["bridge_source_sha256"], **receipt["olean_sha256"]}
    for name, required in hashes.items():
        relative = Path(name)
        if relative.is_absolute() or ".." in relative.parts or relative.parts[:1] != ("MathFleet",):
            raise ValueError(f"unexpected module path {name}")
        if hash_file(modules / relative) != required:
            raise ValueError(f"native package hash mismatch: {relative}")
    for name in ("ProofSort", "PositiveNat", "PositiveForest"):
        if hash_file(SOURCE / (name + ".lean")) != hash_file(modules / f"MathFleet/W406/{name}.lean"):
            raise ValueError(f"the current worker changed the packaged source of {name}")
    facts = {str(DIRECTORY / f"Facts{i:03d}.olean") for i in range(manifest["counts"]["historical_fact_modules"])}
    helpers = {f"MathFleet/W406/{name}.olean" for name in ("ProofSort", "PositiveNat", "ArchivedNat", "CatalogueCore")}
    if set(receipt["olean_sha256"]) != facts | helpers:
        raise ValueError("missing or extraneous numerical olean")
    return manifest, facts

def configure(workspace, package, published, frontier):
    manifest, facts = verify(package, published)
    evidence, formal = workspace / "evidence", workspace / "formal"
    lib = formal / ".lake/build/lib/lean"
    if not (formal / "lean-toolchain").is_file():
        raise ValueError("the pinned canonical formal-conjectures checkout is missing")
    os.environ["W406_REFLECTION"] = "true"
    prepare(evidence)
    req = read_json(evidence / REQUEST)
    original = {m["name"]: m for m in req["modules"]}
    sources = package / "modules"
    def add(name, report=(), source_root=sources):
        path = Path(*name.split(".")).with_suffix(".lean")
        src = source_root / path
        dest = DEV / ("ForestRegistered_" + name.replace(".", "_") + ".lean")
        shutil.copyfile(src, evidence / dest)
        return {"name": name, "path": str(dest), "axioms": list(report)}
    numeric = [original[W406 + "ProofSort"], original[W406 + "PositiveNat"],
               add(W406 + "ArchivedNat", [W406 + "ArchivedNat.Agreement.check_eq", W406 + "ArchivedNat.Agreement.children_eq"]),
               add(W406 + "CatalogueCore")]
    modules = list(numeric)
    for m in req["modules"]:
        name = m["name"]
        if name in {W406 + "ProofSort", W406 + "PositiveNat"}:
            continue
        if name == W114 + "ZeroThree":
            modules.append(add(name, ["ClassifierAgreement.sameClassifier", W406 + "PositiveNative.checkedCanonical"]))
        else:
            modules.append(m)
    append_packed_request(evidence, modules)
    modules.append(add(W406 + "PositiveForest", [W406 + "PositiveForest.terminal", W406 + "PositiveForest.step"]))
    modules.append(add(W406 + "Forest47.Cuts"))
    for i in range(manifest["counts"]["assembly_modules"]):
        modules.append(add(W406 + f"Forest47.Block{i:03d}"))
    modules.append(add(W406 + "Forest47.Root", [W406 + "Forest47.finish47"]))
    final_path = DEV / "ForestRegistered_Complete43.lean"
    (evidence / final_path).write_text((SOURCE / "Complete43.lean").read_text())
    modules.append({"name": W406 + "Complete43", "path": str(final_path),
                    "axioms": [W406 + "Complete43.finish43", W406 + "Complete43.registered_of_zero_cuts"]})
    # Parent W406 verified these precise 1,121 original terminal constructors
    # in native run 47563825147. Recheck them with the original Mathlib predicate.
    renderer = frontier / "render_terminals.py"
    entrypoint = frontier / "RegisteredFrontier.lean"
    if hash_file(renderer) != "6a868dfd70e2762ce9286999b99ba1e10349af1c743083de02d35db37e8e20ed":
        raise ValueError("unexpected terminal frontier renderer")
    if hash_file(entrypoint) != "593230fd4873acfdf6ff84073ea0f9fb011163bd8162d3866ee31c3f8451a1cf":
        raise ValueError("unexpected registered terminal frontier theorem")
    spec = importlib.util.spec_from_file_location("w406_terminal_frontier", renderer)
    terminal = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(terminal)
    with tempfile.TemporaryDirectory() as directory:
        location = Path(directory)
        report = terminal.render(records(evidence, ZERO, ZERO_BLOB), location)
        cutpath = str(DIRECTORY / "Cuts.lean")
        if report["source_sha256"][cutpath] != manifest["source_sha256"][cutpath]:
            raise ValueError("zero and positive proofs supply different CutProofs")
        if (report["terminal"], report["remaining"], report["groups"]) != (1121, 3837, 155):
            raise ValueError("unexpected verified terminal frontier")
        for i in range(report["groups"]):
            modules.append(add(W406 + f"Forest47.Terminals{i:03d}", source_root=location))
        modules.append(add(W406 + "Forest47.TerminalFrontier", [W406 + "Forest47.supplyTerminalCuts"], location))
    frontier_path = DEV / "ForestRegistered_Frontier.lean"
    shutil.copyfile(entrypoint, evidence / frontier_path)
    modules.append({"name": W406 + "RegisteredFrontier", "path": str(frontier_path),
                    "axioms": [W406 + "Complete43.registered_of_nonterminal_cuts"]})
    req["modules"] = modules
    req["purpose"] = "All 3972 positive Derives terms for 47, the full original 43 row, and elimination of 1121 terminal roots, leaving exactly 3837 original nonterminal obligations"
    (evidence / REQUEST).write_text(json.dumps(req, indent=2) + "\n")
    for relative in sorted(facts):
        target = lib / relative
        target.parent.mkdir(exist_ok=True, parents=True)
        shutil.copyfile(sources / relative, target)
    return {"canonical_modules_to_check": len(modules), "historical_fact_oleans_verified": len(facts),
            "original_zero_boundary_obligations": manifest["counts"]["zero_edges"],
            "terminal_roots_discharged": report["terminal"], "remaining_zero_boundary_obligations": report["remaining"],
            "terminal_native_run": 47563825147, "requested_theorem": W406 + "Complete43.registered_of_nonterminal_cuts"}

if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("workspace", type=Path)
    p.add_argument("package", type=Path)
    p.add_argument("published_receipt", type=Path)
    p.add_argument("--frontier", type=Path, default=SOURCE.parent / "zero/frontier",
                   help="W406 terminal frontier sources from the verified 4cdf3e8c checkout")
    args = p.parse_args()
    print(json.dumps(configure(args.workspace.resolve(), args.package.resolve(), args.published_receipt.resolve(),
                               args.frontier.resolve()), indent=2))
