#!/usr/bin/env python3
"""Freeze the exact historical numerical-assembly closure; no Lean execution."""

import argparse
import hashlib
import importlib.util
import json
import subprocess
import sys
import tempfile
from pathlib import Path

sys.dont_write_bytecode = True
BASE = "f1741d46df71efeb21c63c00227de8857a11f7b3"
REL = Path("verification/erdos1191/numerical-assembly/session-0366")
GENERATED_SHA = "09c45b123949af64bccfc762c69d0b3598a15ea455f779e13ea8b8003921c8c8"
ROOT_MODULES = ["LowAnnularProxyMass0366", "lemmas.RemoteAnnularSecondMomentL8f5", "lemmas.LocalHorizonCriterionC022"]
FLAT = {name: "research/math-fleet/workers/w9061606/h2-dyadic/" + name + ".lean"
        for name in ["EndpointTriangle", "DyadicMass", "EndpointScale", "CodeEnergy", "UniformCounts"]}
FLAT.update({name: "lemmas/" + name + ".lean" for name in ["LowAnnularWeightBridge0366", "LowAnnularProxyMass0366"]})
FLAT["W96WeightInput"] = "verification/erdos1191/low-annular/session-0366/deps/W96WeightInput.lean"
EXTRACTOR = "research/math-fleet/workers/w9061606/h2-dyadic/prepare_weight_input.py"
ORIGINAL_W96 = "research/math-fleet/workers/w9061606/verification/warning-free/proofs/Erdos1191.erdos_1191.parts.i.R2.H1.R3.H1.R1.H1.lean"


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", default=".", type=Path)
    args = parser.parse_args()
    repo = args.repo.resolve()
    target = repo / REL
    target.mkdir(parents=True, exist_ok=True)
    spec = importlib.util.spec_from_file_location("bounded_inventory", target / "source_inventory.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    inventory = module.inventory

    def read(path):
        return subprocess.check_output(["git", "-C", str(repo), "show", BASE + ":" + path])

    ordered, rows, pending = [], {}, set()

    def visit(name):
        if name in rows:
            return
        require(name not in pending, "cyclic dependency: " + name)
        pending.add(name)
        original_path = FLAT.get(name, name.replace(".", "/") + ".lean")
        data = read(original_path)
        actual = inventory(data.decode())
        imports = [line.split()[-1] for line in actual["imports"]]
        internal = [dependency for dependency in imports
                    if dependency.split(".")[0] not in {"Mathlib", "Init", "Std", "Lean", "Lake"}]
        for dependency in internal:
            visit(dependency)
        stage_path = name.replace(".", "/") + ".lean"
        candidate_path = REL / "deps" / stage_path
        destination = repo / candidate_path
        destination.parent.mkdir(parents=True, exist_ok=True)
        if destination.exists():
            require(destination.read_bytes() == data, "existing frozen dependency differs: " + name)
        else:
            destination.write_bytes(data)
        rows[name] = {
            "module": name, "candidate_path": str(candidate_path), "stage_path": stage_path,
            "original_path": original_path, "original_commit": BASE, "original_blob": blob(data),
            "candidate_bytes": len(data), "candidate_sha256": sha(data),
            "origin": "deterministic_original_extraction" if name == "W96WeightInput" else "immutable_dependency",
            "internal_imports": internal,
            "native_module_companions_expected": data.startswith(b"module\n"),
            "inventory": actual,
        }
        ordered.append(name)
        pending.remove(name)

    for name in ROOT_MODULES:
        visit(name)
    require(len(ordered) == 31, "reviewed dependency closure must have 31 modules")
    inputs = []
    for original_path, filename, expected_blob, expected_sha in [
        (EXTRACTOR, "prepare_weight_input.py", "27bf50528a6a82e3c46132a9adcbe63c876938f8",
         "c307b4734bcf5ab741700f2d872483e82aeab9d9533d48f8b7222001e263aa89"),
        (ORIGINAL_W96, "W96-source.lean", "cdee8a947b5807285b0800bb85ff051c98c31737",
         "c19239dad954f005c0fcd7de814af62475f8909b0801e26a06ddc6978526e193"),
    ]:
        data = read(original_path)
        require(blob(data) == expected_blob and sha(data) == expected_sha, "reviewed original extraction input")
        candidate_path = REL / "deps" / filename
        (repo / candidate_path).write_bytes(data)
        inputs.append({"candidate_path": str(candidate_path), "original_path": original_path,
                       "original_commit": BASE, "original_blob": expected_blob,
                       "bytes": len(data), "sha256": expected_sha})
    with tempfile.TemporaryDirectory(prefix="extraction-preflight-", dir=target) as temporary:
        output = Path(temporary) / "W96WeightInput.lean"
        argv = [sys.executable, "-I", str(repo / inputs[0]["candidate_path"]),
                str(repo / inputs[1]["candidate_path"]), str(output)]
        proc = subprocess.run(argv, capture_output=True)
        require(proc.returncode == 0 and proc.stderr == b"", "actual original extractor execution failed")
        generated = output.read_bytes()
        require(sha(generated) == GENERATED_SHA and proc.stdout == (GENERATED_SHA + "\n").encode(),
                "exact original generated W96 bytes")
        require(generated == (repo / rows["W96WeightInput"]["candidate_path"]).read_bytes(),
                "generated input differs from frozen baseline copy")
    provenance = {
        "session_id": "sess-20261211-2239-0366", "baseline_commit": BASE,
        "sources": [rows[name] for name in ordered], "extraction_inputs": inputs,
        "extraction_stdout": proc.stdout.decode(), "extraction_stderr": proc.stderr.decode(),
        "extraction_exit": proc.returncode,
        "source_only_original_extraction_executed": True,
        "actual_Lean_verification": "PENDING", "registered_H2_proved": False,
        "root_proved": False, "stock_verdict": None,
    }
    (target / "dependency-provenance.json").write_text(json.dumps(provenance, indent=2) + "\n")
    print(json.dumps({
        "baseline": BASE, "modules": ordered,
        "public_declarations": sum(len(rows[name]["inventory"]["public_declarations"]) for name in ordered),
        "original_prints": sum(len(rows[name]["inventory"]["original_prints"]) for name in ordered),
        "original_source_bytes": sum(rows[name]["candidate_bytes"] for name in ordered),
        "dependency_provenance_sha256": sha((target / "dependency-provenance.json").read_bytes()),
        "original_extraction": "MATCHED_EXACTLY", "Lean_executed": False,
    }, indent=2))


if __name__ == "__main__":
    main()
