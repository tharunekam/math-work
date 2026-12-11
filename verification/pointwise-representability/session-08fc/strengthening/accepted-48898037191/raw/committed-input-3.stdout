#!/usr/bin/env python3
"""Pin six exact strengthening sources and their independent contracts.

Refresh after committing sources: python make_request.py --checkpoint <commit>
Check reproducibility without writing: python make_request.py --check
This generator does not compile Lean or claim mathematical acceptance.
"""
import argparse
import copy
import importlib.util
import json
from pathlib import Path
import re
import subprocess
import sys

sys.dont_write_bytecode = True
PACKET = Path(__file__).resolve().parent
ROOT = PACKET.parents[3]
RUNNER = PACKET / "runner.py"
spec = importlib.util.spec_from_file_location("sun_strengthening_runner", RUNNER)
runner = importlib.util.module_from_spec(spec)
spec.loader.exec_module(runner)


def committed(path):
    return subprocess.check_output(
        ["git", "show", runner.SOURCE_CHECKPOINT + ":" + path], cwd=ROOT)


def binding(raw):
    return {"sha256": runner.sha256(raw), "git_blob": runner.git_blob(raw)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--checkpoint")
    args = parser.parse_args()
    if args.checkpoint:
        runner.require(not args.check and re.fullmatch(r"[0-9a-f]{40}", args.checkpoint),
                       "use a full immutable commit only when refreshing")
        runner.SOURCE_CHECKPOINT = args.checkpoint
    runner.require(re.fullmatch(r"[0-9a-f]{40}", runner.SOURCE_CHECKPOINT),
                   "commit the exact source/contract checkpoint before generating")
    baseline = None
    for path, digest in runner.BASELINE_FILES.items():
        raw = (ROOT / path).read_bytes()
        runner.require(runner.sha256(raw) == digest and raw == committed(path),
                       "original verification input changed: " + path)
        if path.endswith("request.json"):
            baseline = json.loads(raw)
    runner.require(baseline is not None and len(baseline["sources"]) == 3,
                   "original three-source request absent")
    sources = copy.deepcopy(baseline["sources"])
    for item in sources:
        raw = (ROOT / item["path"]).read_bytes()
        runner.require(raw == committed(item["path"]), "original source changed")
        runner.require(binding(raw) == {k: item[k] for k in ("sha256", "git_blob")},
                       "original source digest differs")
    for path, module, namespace in runner.MODULES[3:]:
        raw = (ROOT / path).read_bytes()
        runner.require(raw == committed(path), "new source differs from checkpoint: " + path)
        code, public, private = runner.census(raw, namespace)
        sources.append(dict(path=path, module=module, namespace=namespace,
                            git_blob=runner.git_blob(raw), sha256=runner.sha256(raw),
                            public_theorems=public, private_theorems=private,
                            imports=runner.imports_of(code)))
    runner.require([(s["path"], s["module"], s["namespace"]) for s in sources]
                   == runner.MODULES, "ordered six-module manifest differs")
    parts = {}
    for path, _ in runner.CONTRACT_FILES:
        raw = (ROOT / path).read_bytes()
        runner.require(raw == committed(path), "contract differs from checkpoint: " + path)
        parts[path] = raw
    contract, contract_names = runner.build_contract(parts)
    new_names = [n for source in sources[3:] for n in source["public_theorems"]]
    runner.require(contract_names[2:] == [n.replace(".", "Contract.", 1) for n in new_names],
                   "every new public theorem needs an independent contract")
    runner.require(runner.sha256(runner.PRODUCT_CONTRACT.encode()) == baseline["contract_sha256"],
                   "original product contract changed")
    input_paths = set(runner.BASELINE_FILES) | set(parts) | {
        runner.PACKET + "/make_request.py", ".github/workflows/sun-product-strengthening-08fc.yml",
    }
    names = [n for s in sources for n in s["public_theorems"]] + contract_names
    runner.require(len(names) == len(set(names)), "duplicate named audit target")
    request = dict(
        session=runner.SESSION, registered_problem_solved=False,
        formal=runner.FORMAL, mathlib=runner.MATHLIB,
        source_checkpoint=runner.SOURCE_CHECKPOINT,
        contract_sha256=runner.sha256(contract.encode()), contract_names=contract_names,
        inputs={p: binding((ROOT / p).read_bytes()) for p in sorted(input_paths)},
        sources=sources, audit_names=names,
    )
    encoded = (json.dumps(request, indent=2) + "\n").encode()
    digest = runner.sha256(encoded)
    request_path = PACKET / "request.json"
    if args.check:
        runner.require(request_path.read_bytes() == encoded, "request bytes are stale")
        runner.require(runner.REQUEST_SHA256 == digest, "runner request digest is stale")
    else:
        request_path.write_bytes(encoded)
        updated = RUNNER.read_text()
        for name, value in (("SOURCE_CHECKPOINT", runner.SOURCE_CHECKPOINT), ("REQUEST_SHA256", digest)):
            updated, count = re.subn(r'^' + name + r' = "[^"]*"$',
                                    name + ' = "' + value + '"', updated, flags=re.M)
            runner.require(count == 1, "ambiguous pin assignment: " + name)
        RUNNER.write_text(updated)
    print(json.dumps({"source_modules": len(sources), "original_modules": 3,
                      "public_theorems": len(names) - len(contract_names),
                      "private_theorems": sum(len(s["private_theorems"]) for s in sources),
                      "contracts": len(contract_names), "audit_names": len(names),
                      "source_checkpoint": runner.SOURCE_CHECKPOINT,
                      "request_sha256": digest, "mode": "check" if args.check else "refresh"}))


if __name__ == "__main__":
    main()
