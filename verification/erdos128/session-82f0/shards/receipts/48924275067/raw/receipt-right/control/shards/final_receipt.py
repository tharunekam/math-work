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
    parser.add_argument("--artifact-index", required=True)
    parser.add_argument("--download-report", required=True)
    parser.add_argument("--bundles", required=True)
    parser.add_argument("--output", required=True)
    args = parser.parse_args()
    out = empty_directory(args.output)
    for label, root in (("proof", args.proof), ("environment", args.environment)):
        for name in all_files(root):
            if label == "proof" and name.startswith("objects/") and not name.endswith(".lean"):
                continue
            dest = "original-produced-SHA256SUMS" if name == "SHA256SUMS" else name
            copy_file(file_at(root, name), out, label + "/" + dest)
    for name, path in (("artifact-index.json", args.artifact_index), ("download-report.json", args.download_report)):
        copy_file(path, out, name)
    for shard in ("left", "right"):
        receipt = Path(args.bundles) / ("receipt-" + shard)
        copy_file(file_at(receipt, "bundle.json"), out, "imported-bundles/" + shard + ".json")
    manifest = [{"path": p, **binding(file_at(out, p))} for p in all_files(out)]
    write_json(out / "receipt-manifest.json", {"kind": "E128_TWO_SHARD_FINAL_RAW_RECEIPT", "files": manifest,
               "compiled_objects_included": False, "registered_stock_verdict": None,
               "acceptance_requires_authenticated_proof_verdict": True})
    print(json.dumps({"raw_files": len(manifest), "compiled_objects_included": False}))


if __name__ == "__main__":
    main()
