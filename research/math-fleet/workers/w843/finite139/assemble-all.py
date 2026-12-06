"""Assemble the eighteen concrete width-414 source proofs and the canonical endpoint theorem."""
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location
import json
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
COMMON = HERE.parent / "finite-next"


def read(path):
    return json.loads(path.read_bytes())


def load(name, path):
    spec = spec_from_file_location(name, path)
    module = module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def assemble(certificates, manifest, destination):
    destination.mkdir(parents=True)
    roots = read(HERE / "alignment-seven.json")
    if json.loads(subprocess.check_output(["node", str(HERE / "plan-seven.mjs")])) != roots:
        raise ValueError("affine plan did not reproduce")
    audit = load("exact_source_checker", HERE / "integer-seven.py")
    if audit.check_plan(roots) != 278460:
        raise ValueError("unexpected residue identity count")
    supplied = manifest["explicit_source_classes"]
    if (len(supplied) != len(roots["representatives"]) or
            [entry["phase"] for entry in supplied] != roots["representatives"]):
        raise ValueError("the completed certificate manifest must contain all eighteen source classes in order")
    subprocess.run(["node", str(HERE / "export-seven.mjs"), str(HERE / "alignment-seven.json"),
                    str(HERE / "witness139.json"), str(destination)], check=True)
    for name, expected in read(HERE / "seven-source-sha256.json").items():
        if sha256((destination / name).read_bytes()).hexdigest() != expected:
            raise ValueError("alignment source differs: " + name)
    for name in ("WeightedCover", "Transport"):
        shutil.copyfile(COMMON / (name + ".lean"), destination / (name + ".lean"))
    modules = (destination / "modules.txt").read_text().splitlines()
    contract = read(destination / "declarations.json")
    exporter = load("exact_bucket_source", HERE / "check-bucket.py")
    source_roots = []
    leaf_count = 0
    for entry in supplied:
        b, c, r = entry["phase"].split("-")
        label = b + c + "-" + r
        if entry["file"] != label + ".json":
            raise ValueError("malformed certificate path")
        path = certificates / entry["file"]
        raw = path.read_bytes()
        if len(raw) != entry["bytes"] or sha256(raw).hexdigest() != entry["sha256"]:
            raise ValueError("certificate digest differs: " + label)
        with TemporaryDirectory() as tmp:
            source = Path(tmp) / "original"
            piece, checks = exporter.export(label, source, path)
            if piece["source_sha256"] != entry["sha256"] or piece["leaves"] != entry["proof"]["leaves"]:
                raise ValueError("bucket exporter disagrees with the checked source")
            leaf_count += piece["leaves"]
            root = piece["root_module"]
            expected = "Fleet687.Exact139.blocked_p2r0_p3r" + b + "_p5r" + c + "_p7r" + r
            if checks.get(root) != [expected] or piece["declaration"] != expected:
                raise ValueError("incorrect bucket root declaration")
            for module in (source / "modules.txt").read_text().splitlines():
                if not module.isidentifier():
                    raise ValueError("invalid Lean module name")
                src = source / (module + ".lean")
                dest = destination / src.name
                if dest.exists():
                    if module not in ("WeightedCover", "Spec139") or src.read_bytes() != dest.read_bytes():
                        raise ValueError("inconsistent shared Lean module: " + module)
                    continue
                shutil.copyfile(src, dest)
                modules.append(module)
            contract[root] = [expected]
            source_roots.append(root)
    if len(source_roots) != 18 or leaf_count != manifest["weighted_leaves"]:
        raise ValueError("incomplete checked source family")
    endpoint_contract = read(HERE / "endpoint-contract.json")
    if endpoint_contract["WeightedCover"] != contract["WeightedCover"]:
        raise ValueError("shared weighted contract differs")
    contract["Bounds139"] = endpoint_contract["Bounds139"]
    contract["Exact139"] = ["Fleet687.Exact139.exact_on_interval"]
    for name in ("Bounds139", "Exact139"):
        shutil.copyfile(HERE / (name + ".lean"), destination / (name + ".lean"))
        modules.append(name)
    actual_imports = {line.split()[-1] for line in (destination / "Exact139.lean").read_text().splitlines()
                      if line.startswith("import ")}
    if actual_imports != set(source_roots) | {"Bounds139", "SevenCases139"}:
        raise ValueError("final theorem imports differ from verified root modules")
    if len(modules) != len(set(modules)) or sum(map(len, contract.values())) != 118:
        raise ValueError("duplicate module or incomplete axiom contract")
    (destination / "modules.txt").write_text("\n".join(modules) + "\n", encoding="utf-8", newline="\n")
    (destination / "declarations.json").write_text(json.dumps(contract, indent=2) + "\n", encoding="utf-8", newline="\n")
    return {"cutoff": 139, "width": 414, "modules": len(modules), "axiom_reports": 118,
            "weighted_leaves": leaf_count, "root_modules": source_roots}


if __name__ == "__main__":
    certificates, manifest, out = map(Path, sys.argv[1:])
    report = assemble(certificates, read(manifest), out)
    print(json.dumps(report, indent=2))
