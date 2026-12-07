"""Build a two-file Lean reproduction of the long-rectangle theorem."""
import argparse
import hashlib
import json
import re
from pathlib import Path


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sources", required=True, type=Path)
    parser.add_argument("--output", required=True, type=Path)
    parser.add_argument("--manifest", required=True, type=Path)
    args = parser.parse_args()
    sources = args.sources
    visited = {"Mathlib"}
    ordered = []

    def visit(name):
        if name in visited:
            return
        raw = (sources / (name + ".lean")).read_bytes()
        lines = raw.decode().splitlines()
        imports = [line[7:] for line in lines if line.startswith("import ")]
        for dependency in imports:
            if re.fullmatch(r"\w+", dependency) is None:
                raise ValueError(f"Unsupported import in {name}: {dependency}")
            visit(dependency)
        visited.add(name)
        ordered.append((name, raw, lines, imports))

    visit("GhostH1Result")
    if len(ordered) != 97:
        raise ValueError("Unexpected physical H1 source closure")
    h1_manifest = args.sources.parent / "h1-preflight" / "H1_BUNDLE_MANIFEST.json"
    if not h1_manifest.exists():
        h1_manifest = args.sources.parent.parent / "wastlund-h1" / "step-preflight" / "H1_BUNDLE_MANIFEST.json"
    expected = {m["module"]: m["sha256"] for m in json.loads(h1_manifest.read_bytes())["modules"]}
    for name, raw, _, _ in ordered:
        if hashlib.sha256(raw).hexdigest() != expected[name]:
            raise ValueError(f"Physical H1 source changed: {name}")
    standalone = (sources / "GhostHOneStepCandidate.lean").read_bytes()
    h1_sha = hashlib.sha256(standalone).hexdigest()
    if h1_sha != "35d8b376531a4647e7b3ef462df631d408a1e75c408e287acc0d040debb26463":
        raise ValueError("Unexpected standalone H1 file")
    ordered.clear()
    visit("QueueLongDimensionArray")
    parts = ["import GhostHOneStepCandidate\n"]
    modules = []
    for name, raw, lines, imports in ordered:
        body = "\n".join(line for line in lines if not line.startswith(("import ", "#print axioms ")))
        starts = len(re.findall(r"^(?:noncomputable section|section(?:\s+\w+)?|namespace\s+\S+)[ \t]*$", body, re.M))
        ends = len(re.findall(r"^end(?:\s+\S+)?[ \t]*$", body, re.M))
        if starts - ends not in (0, 1):
            raise ValueError(f"Unbalanced file scope in {name}")
        parts.append(f"/- Source module: {name} -/\nsection\n{body.strip()}\n" +
                     "end\n" * (starts - ends + 1))
        modules.append({"name": name, "imports": imports, "sha256": hashlib.sha256(raw).hexdigest()})
    blob = "\n".join(parts).encode()
    if re.search(rb"\b(?:sorry|admit|axiom|unsafe|native_decide|implemented_by|extern)\b", blob):
        raise ValueError("Unexpected declaration or evaluation shortcut")
    args.output.write_bytes(blob)
    args.manifest.write_text(json.dumps({"h1_source_modules": 97, "h1_standalone_sha256": h1_sha,
        "modules": modules, "bytes": len(blob), "sha256": hashlib.sha256(blob).hexdigest()},
        indent=2) + "\n")
    print(len(modules), len(blob), hashlib.sha256(blob).hexdigest())


if __name__ == "__main__":
    main()
