#!/usr/bin/env python3
"""Keep final raw evidence separate from imported and newly compiled objects."""
import argparse
import json
from pathlib import Path
import sys

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
from bundles import all_files, binding, copy_file, empty_directory, file_at, require
from common import write_json


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--proof", required=True)
    parser.add_argument("--environment", required=True)
    parser.add_argument("--materialization", required=True)
    parser.add_argument("--objects-output", required=True)
    parser.add_argument("--artifact-index", required=True)
    parser.add_argument("--download-report", required=True)
    parser.add_argument("--bundles", required=True)
    parser.add_argument("--output", required=True)
    args = parser.parse_args()
    out = empty_directory(args.output)
    for label, root in (("proof", args.proof), ("environment", args.environment), ("source-materialization", args.materialization)):
        for name in all_files(root):
            if label == "proof" and name.startswith("objects/") and not name.endswith(".lean"):
                continue
            dest = "original-produced-SHA256SUMS" if name == "SHA256SUMS" else name
            copy_file(file_at(root, name), out, label + "/" + dest)
    for name, path in (("artifact-index.json", args.artifact_index), ("download-report.json", args.download_report)):
        copy_file(path, out, name)
    for shard in tuple(f"s{i:02d}" for i in range(16)):
        receipt = Path(args.bundles) / ("receipt-" + shard)
        copy_file(file_at(receipt, "bundle.json"), out, "imported-bundles/" + shard + ".json")
    manifest = [{"path": p, **binding(file_at(out, p))} for p in all_files(out)]
    write_json(out / "receipt-manifest.json", {"kind": "E128_FULL_D1_FINAL_RAW_RECEIPT", "files": manifest,
               "compiled_objects_included": False, "registered_stock_verdict": None,
               "acceptance_requires_authenticated_proof_verdict": True})
    verdict = json.loads(file_at(args.proof, "verdict.json").read_bytes())
    require(verdict["status"] == "passed" and verdict["full_donor_asserted"] is True,
            "Final objects require actual passed full-domain gates")
    object_root = empty_directory(args.objects_output)
    names = [entry["module"] for entry in verdict["objects"]]
    require(len(names) == len(set(names)) == 59, "Wrong final new-object coverage")
    from bundles import module_path, require_binding
    for entry in verdict["objects"]:
        source = file_at(Path(args.proof) / "objects", module_path(entry["module"]))
        require_binding(source, entry)
        copy_file(source, object_root, "objects/" + module_path(entry["module"]))
    write_json(object_root / "manifest.json", {"kind": "E128_FULL_D1_NEW_FINAL_OBJECTS",
        "identity": verdict["identity"], "source_commit": verdict["source_commit"],
        "verdict": binding(file_at(args.proof, "verdict.json")), "objects": verdict["objects"],
        "imported_leaf_or_foundation_objects_reexported": False,
        "original_imports_retained_as_exact_shard_artifacts": True})
    print(json.dumps({"raw_files": len(manifest), "compiled_objects_included": False, "new_final_objects": len(names)}))


if __name__ == "__main__":
    main()
