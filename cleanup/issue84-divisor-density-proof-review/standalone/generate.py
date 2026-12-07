"""Build A071324Median.lean from the extracted, pinned 20-module run.

Usage: python generate.py PATH/TO/run-47268400476/raw
Only the Python standard library is required. Files are written next to this script.
"""

import argparse
import hashlib
import json
from pathlib import Path


MANIFEST_SHA256 = "0722543fd497d7c738db4b218740b39df7516955905fb542e0fb21a8691a3faf"
OUTPUT_DIRECTORY = Path(__file__).resolve().parent


def digest(data):
    return hashlib.sha256(data).hexdigest()


def verified_bytes(path, expected_digest):
    data = path.read_bytes()
    if digest(data) != expected_digest:
        raise ValueError(f"Source digest mismatch for {path.name}")
    return data


def generate(raw):
    manifest = json.loads(verified_bytes(raw / "manifest.json", MANIFEST_SHA256))
    modules = manifest["modules"]
    if modules[0]["name"] != "A071324Statement" or modules[-1]["name"] != "MedianProof":
        raise ValueError("Unexpected endpoints in source order")
    result = bytearray()
    seen = {"Mathlib"}
    inputs = []
    for module in modules:
        name = module["name"]
        source = verified_bytes(raw / f"{name}.lean", module["sha256"])
        lines = source.splitlines(keepends=True)
        imports = []
        while lines and lines[0].startswith(b"import "):
            dependency = lines.pop(0).decode("ascii").split()[1]
            if dependency not in seen:
                raise ValueError(f"{name} imports unavailable {dependency}")
            imports.append(dependency)
        if not imports or name in seen:
            raise ValueError(f"Invalid module order at {name}")
        seen.add(name)
        if name == "A071324Statement":
            result.extend(source)
            removed = []
        else:
            result.extend(f"\n/- Source module: {name}.lean -/\nsection\n".encode())
            result.extend(b"".join(lines))
            result.extend(b"\nend\n")
            removed = imports
        inputs.append({"name": name, "sha256": module["sha256"], "imports_removed": removed})

    if len(result) > 524288:
        raise ValueError("Bundle exceeds the requested size limit")
    source_name = "A071324Median.lean"
    (OUTPUT_DIRECTORY / source_name).write_bytes(result)
    provenance = {
        "frozen_source_run": "https://github.com/tharunekam/math-work/actions/runs/47268400476",
        "source_commit": "206bad68662383e4f56630f831b2a5201df56e7e",
        "source_artifact_id": "15809299109",
        "source_manifest_sha256": MANIFEST_SHA256,
        "lean_version": "4.33.1",
        "mathlib_revision": "0df444a360eaa60ab8c11dca51a86af692955474",
        "construction": "The original statement file is the byte-exact prefix. Every subsequent module retains its complete byte-exact body after its leading imports, enclosed in an anonymous section to bound local command state. Input order follows the checked manifest.",
        "identifier_renames": {},
        "inputs_in_order": inputs,
        "output": {"filename": source_name, "size_bytes": len(result), "sha256": digest(result)},
        "theorem": "A071324.median : A071324.MedianConjecture",
    }
    (OUTPUT_DIRECTORY / "generation.json").write_text(json.dumps(provenance, indent=2) + "\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("raw", type=Path, help="extracted hosted run source and manifest directory")
    generate(parser.parse_args().raw)
