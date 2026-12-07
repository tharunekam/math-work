"""Reproduce the complete registered W402 proof from source-hashed modules."""
from pathlib import Path
import argparse
import hashlib
import json
import re

ROOT = Path(__file__).resolve().parents[2]

def digest(source):
    return hashlib.sha256(source).hexdigest()

def body(source):
    return "\n".join(line for line in source.splitlines()
                     if not line.startswith(("import ", "#print axioms "))).strip()

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    manifest = json.loads((Path(__file__).parent / "manifest.json").read_text())
    modules = {}
    imports = set()
    known = {entry["name"] for entry in manifest["modules"]}
    for entry in manifest["modules"]:
        raw = (ROOT / entry["path"]).read_bytes()
        if digest(raw) != entry["sha256"] or len(raw) != entry["bytes"]:
            raise ValueError("Module identity changed: " + entry["name"])
        source = raw.decode("utf-8")
        modules[entry["name"]] = source
        for dependency in re.findall(r"^import (\S+)$", source, re.MULTILINE):
            if dependency not in known:
                if dependency != "Init" and not dependency.startswith("Mathlib"):
                    raise ValueError("Unexpected external import: " + dependency)
                if dependency != "Init":
                    imports.add(dependency)
    original = manifest["original_reduction_bodies"]
    reduction = modules["MinimalDegreeReduction"]
    for name, entry in original.items():
        raw = (ROOT / entry["path"]).read_bytes()
        if digest(raw) != entry["sha256"] or len(raw) != entry["bytes"]:
            raise ValueError("Accepted reduction changed: " + name)
        if body(raw.decode("utf-8")) not in reduction:
            raise ValueError("An accepted reduction body is missing: " + name)
    canonical = "OMAReductions.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1"
    output = "import " + canonical + "\n"
    output += "".join("import " + name + "\n" for name in sorted(imports))
    output += "\n/-! A power-of-two cycle in every graph on three through twenty-one vertices with at most two degree-two exceptions. -/\n"
    output += "\n\n".join(body(modules[entry["name"]]).replace("/-!", "/-")
                              for entry in manifest["modules"])
    output += "\n\ntheorem OMA.solution : " + manifest["declaration"] + " := W402.ConcreteMemo.bounded_two_defects\n"
    raw = output.encode("utf-8")
    if digest(raw) != manifest["sha256"] or len(raw) != manifest["source_bytes"]:
        raise ValueError("Assembled proof differs")
    if len(raw) > manifest["size_limit"]:
        raise ValueError("Assembled proof exceeds the registered limit")
    if re.search(r"\b(sorry|admit|axiom|native_decide|implemented_by|unsafe)\b", output):
        raise ValueError("Unexpected unverified declaration or tactic")
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_bytes(raw)
    print(json.dumps({"path": str(args.output), "bytes": len(raw), "sha256": digest(raw)}))

if __name__ == "__main__":
    main()
