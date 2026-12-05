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
import re
import subprocess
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

def documented(source):
    """Add a module description to the parent worker's verified Init-only proof text."""
    if "/-!" in source:
        return source
    headers = list(re.finditer(r"^import [A-Za-z_0-9.]+\n", source, flags=re.MULTILINE))
    if not headers:
        raise ValueError("missing original frontier import")
    offset = headers[-1].end()
    return source[:offset] + "\n/-! Original W114 zero-cut constructors certified by the W406 continuation. -/\n" + source[offset:]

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
    def add(name, report=(), source_root=sources, module_doc=False):
        path = Path(*name.split(".")).with_suffix(".lean")
        src = source_root / path
        dest = DEV / ("ForestRegistered_" + name.replace(".", "_") + ".lean")
        if module_doc:
            (evidence / dest).write_text(documented(src.read_text()))
        else:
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
            modules.append(add(W406 + f"Forest47.Terminals{i:03d}", source_root=location, module_doc=True))
        modules.append(add(W406 + "Forest47.TerminalFrontier", [W406 + "Forest47.supplyTerminalCuts"], location, module_doc=True))
    frontier_path = DEV / "ForestRegistered_Frontier.lean"
    (evidence / frontier_path).write_text(documented(entrypoint.read_text()))
    modules.append({"name": W406 + "RegisteredFrontier", "path": str(frontier_path),
                    "axioms": [W406 + "Complete43.registered_of_nonterminal_cuts"]})
    # Native run 47564488968 checked all of these original one-row trees.
    small_script = frontier / "render_small.cjs"
    if hash_file(small_script) != "9feaf1a0786278244944f78933166cb728ddca4fb7b9398c68e49c00cebcaedc" or hash_file(frontier / "replay_frontier.cjs") != "86a0611801805600d922441a9a1ce963b4a4d658764230c0c217a4334153bb8e":
        raise ValueError("unexpected singleton proof renderer or replay")
    with tempfile.TemporaryDirectory() as directory:
        location = Path(directory)
        command = ["node", str(small_script), str(evidence), str(location), "1"]
        stats = json.loads(subprocess.check_output(command, text=True))
        expected = {"root_limit": 1, "remaining": 2411, "discharged": 2547, "proved_rows": 2547,
                    "terminal": 1121, "priced": 1426, "parts": 230}
        if stats != expected:
            raise ValueError("unexpected original singleton partition")
        directory = location / DIRECTORY
        for i in range(155):
            parts = sorted(directory.glob(f"Small{i:03d}Part*.lean"))
            for part in parts:
                modules.append(add(W406 + "Forest47." + part.stem, source_root=location, module_doc=True))
            modules.append(add(W406 + f"Forest47.SmallGroup{i:03d}", source_root=location, module_doc=True))
        modules.append(add(W406 + "Forest47.SmallFrontier", [W406 + "Forest47.supplySmallCuts"], location, module_doc=True))
    final_small = DEV / "ForestRegistered_Singletons.lean"
    shutil.copyfile(SOURCE / "RegisteredSingletons.lean", evidence / final_small)
    modules.append({"name": W406 + "RegisteredSingletons", "path": str(final_small),
                    "axioms": [W406 + "Complete43.registered_of_larger_cuts"]})
    req["modules"] = modules
    req["purpose"] = "All 3972 positive Derives terms for 47, the full original 43 row, and elimination of all 2547 original singleton roots, leaving exactly 2411 original zero subtrees with descendants"
    (evidence / REQUEST).write_text(json.dumps(req, indent=2) + "\n")
    for relative in sorted(facts):
        target = lib / relative
        target.parent.mkdir(exist_ok=True, parents=True)
        shutil.copyfile(sources / relative, target)
    return {"canonical_modules_to_check": len(modules), "historical_fact_oleans_verified": len(facts),
            "original_zero_boundary_obligations": manifest["counts"]["zero_edges"],
            "terminal_roots_discharged": report["terminal"], "priced_singletons_discharged": stats["priced"],
            "remaining_zero_boundary_obligations": stats["remaining"], "terminal_native_run": 47563825147,
            "singleton_native_run": 47564488968, "requested_theorem": W406 + "Complete43.registered_of_larger_cuts"}

if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("workspace", type=Path)
    p.add_argument("package", type=Path)
    p.add_argument("published_receipt", type=Path)
    p.add_argument("--frontier", type=Path, default=SOURCE.parent / "zero/frontier",
                   help="W406 zero/frontier directory at the verified 5a3ba54c checkout, with sibling zero/direct sources")
    args = p.parse_args()
    print(json.dumps(configure(args.workspace.resolve(), args.package.resolve(), args.published_receipt.resolve(),
                               args.frontier.resolve()), indent=2))
