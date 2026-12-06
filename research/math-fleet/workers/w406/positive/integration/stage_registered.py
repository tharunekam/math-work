"""Build the source graph for the original 47 forest and the disjoint repaired 43 proof."""
import argparse
from graphlib import TopologicalSorter
import hashlib
import json
from pathlib import Path
import re
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import make_zero_transport
import render_positive_forest
import stage_forest
import stage_repaired


def digest(text):
    return hashlib.sha256(text.encode()).hexdigest()


def read_plan(name):
    return json.loads((HERE / name).read_text())


def put(root, relative, text):
    destination = root / relative
    destination.parent.mkdir(parents=True, exist_ok=True)
    if destination.exists() and destination.read_text() != text:
        raise ValueError("Conflicting sources for module " + relative)
    destination.write_text(text)


def module_path(name):
    return name.replace(".", "/") + ".lean"


def graph(root):
    sources = {}
    local = {}
    for path in sorted((root / "MathFleet").rglob("*.lean")):
        relative = path.relative_to(root)
        name = ".".join(relative.with_suffix("").parts)
        text = path.read_text()
        imports = re.findall(r"^import ([A-Za-z_0-9.]+)$", text, re.MULTILINE)
        sources[name] = {"path": str(relative), "sha256": digest(text), "imports": imports}
        local[name] = [dependency for dependency in imports if dependency.startswith("MathFleet.")]
    missing = sorted({dependency for imports in local.values() for dependency in imports} - sources.keys())
    if missing:
        raise ValueError("Missing source modules: " + ", ".join(missing))
    return sources, list(TopologicalSorter(local).static_order())


def stage(repo, archive, original, prepared, output):
    if output.exists() and any(output.iterdir()):
        raise ValueError("Use an empty output to avoid mixing earlier modules")
    output.mkdir(parents=True, exist_ok=True)
    plan = read_plan("original-forest-source-plan.json")
    repaired = read_plan("isolated-positive-source-plan.json")
    input_module = {entry["original"]: entry for entry in repaired["modules"]}
    stage_repaired.materialize(prepared, output)
    with tempfile.TemporaryDirectory() as temp:
        temporary = Path(temp)
        zero = temporary / "zero"
        zero.mkdir()
        make_zero_transport.materialize(repo, zero, False)
        full = "MathFleet/W114/OriginalZeroThree.lean"
        for name in ("MathFleet/W114/ZeroThree.lean", "MathFleet/W406/ZeroTransportCore.lean",
                     "MathFleet/W406/ZeroTransport.lean"):
            put(output, name, (zero / name).read_text())

        # The original catalogue equality uses W114's private executable definitions.
        # It stays in the very same Lean module as the renamed original soundness proof.
        forest = stage_forest.stage(archive, original, temporary / "catalogue")
        original_with_agreement = forest.pop("MathFleet/W114/ZeroThree.lean")
        spec = plan["original_soundness"]
        if digest(original_with_agreement) != spec["original_with_catalogue_sha256"]:
            raise ValueError("Unexpected original checker and catalogue transport")
        joined, count = stage_repaired.rename_lean(
            original_with_agreement, {"MathFleet.W114.ZeroThree": spec["module"]})
        if (digest(joined) != spec["sha256"] or count != spec["renamed_identifiers"]
                or (zero / full).read_text() not in joined):
            raise ValueError("Original soundness and catalogue transport differ from their pins")
        put(output, full, joined)
        for name, text in forest.items():
            put(output, name, text)

    # These are precisely the generic soundness dependencies of PositiveForest.
    # The certified numerical catalogue and all 125 old fact modules keep their evaluator.
    for entry in plan["generic_modules"]:
        name = entry["module"]
        text = (prepared / input_module[name]["input_path"]).read_text()
        if digest(text) != entry["original_sha256"]:
            raise ValueError("Unexpected original accepted source for " + name)
        if name == "MathFleet.W114.PositiveCheck":
            before = "import MathFleet.W114.ZeroThree\n"
            if text.count(before) != 1:
                raise ValueError("Unexpected ZeroThree import in the generic PositiveCheck")
            text = text.replace(before, "import MathFleet.W406.ZeroTransport\n")
        if digest(text) != entry["sha256"]:
            raise ValueError("Unexpected target source for " + name)
        put(output, module_path(name), text)

    published = HERE.parent / "receipts/forest47-postorder-sources.json"
    if digest(published.read_text()) != plan["original_graph_manifest_sha256"]:
        raise ValueError("Unexpected historical forest manifest")
    expected = json.loads(published.read_text())
    generated, counts = render_positive_forest.render(original)
    hashes = {}
    for name, text in generated.items():
        relative = "MathFleet/W406/Forest47/" + name + ".lean"
        put(output, relative, text)
        hashes[relative] = digest(text)
    if {"counts": counts, "source_sha256": hashes} != expected:
        raise ValueError("The historical postorder sources failed to reproduce")
    if digest((output / "MathFleet/W406/PositiveForest.lean").read_text()) != plan["positive_forest_sha256"]:
        raise ValueError("The historical positive assembly rule has changed")
    sources, order = graph(output)
    receipt = {
        "status": "SOURCE_PREPARED_NATIVE_CHECK_PENDING",
        "source_only": True,
        "sources": sources,
        "compile_order": order,
        "historical_forest": counts,
        "historical_numeric_fact_modules": 125,
        "archived_core_sha256": make_zero_transport.CORE_SHA256,
        "original_full_with_historical_catalogue_sha256": plan["original_soundness"]["sha256"],
        "join": {"zero": "MathFleet.W406.Forest47.CutProofs",
                 "inner": "MathFleet.W406.Forest47.finish47",
                 "outer": "MathFleet.W406.Repaired43.registered_from_original47"},
    }
    (output / "registered-forest-source-manifest.json").write_text(json.dumps(receipt, indent=2) + "\n")
    return receipt


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repository", type=Path, help="W406 source containing the pinned reflection core inputs")
    parser.add_argument("archived_numeric", type=Path, help="Original W406 checkout at 529b1226")
    parser.add_argument("original_w114", type=Path, help="Unmodified W114 checkout at 65636a52")
    parser.add_argument("prepared_green_w114", type=Path, help="Separate W114 checkout after W406 reflection prepare.py")
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    result = stage(args.repository, args.archived_numeric, args.original_w114,
                   args.prepared_green_w114, args.output)
    print(json.dumps({"status": result["status"], "modules": len(result["sources"]),
                      "historical_forest": result["historical_forest"]}, indent=2))
