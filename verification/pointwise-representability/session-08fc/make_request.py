#!/usr/bin/env python3
"""Pin the 48 unchanged predecessors and the one new application source.

Run without arguments to refresh request.json and the runner's request digest.
Run with --check for a read-only reproducibility check before committing.
Neither mode compiles Lean or claims a mathematical verification result.
"""
import argparse
import copy
import hashlib
import importlib.util
import json
from pathlib import Path
import re
import subprocess
import sys

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parents[3]
PACKET = Path(__file__).resolve().parent
RUNNER = PACKET / "runner.py"
spec = importlib.util.spec_from_file_location("sun_application_runner", RUNNER)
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
    args = parser.parse_args()
    baselines = {}
    for path, digest in runner.BASELINE_FILES.items():
        raw = (ROOT / path).read_bytes()
        runner.require(runner.sha256(raw) == digest, "baseline changed: " + path)
        runner.require(raw == committed(path), "baseline differs from ownership checkpoint")
        if path.endswith("request.json"):
            baselines[path] = json.loads(raw)
    numerical, product = baselines.values()
    sources = copy.deepcopy(numerical["sources"])
    by_module = {s["module"]: s for s in sources}
    for item in product["sources"]:
        if item["module"] in by_module:
            runner.require(item == by_module[item["module"]], "overlap disagrees")
        else:
            sources.append(copy.deepcopy(item))
    runner.require(len(sources) == 48, "expected exactly 48 original modules")
    for item in sources:
        raw = committed(item["path"])
        runner.require(binding(raw) == {k: item[k] for k in ("sha256", "git_blob")},
                       "original source differs: " + item["path"])
        if (ROOT / item["path"]).exists():
            runner.require((ROOT / item["path"]).read_bytes() == raw,
                           "working source differs: " + item["path"])
    path, module, namespace = runner.MODULES[-1]
    raw = (ROOT / path).read_bytes()
    runner.require(raw == committed(path), "application differs from immutable source checkpoint")
    code, public, private = runner.census(raw, namespace)
    sources.append(dict(path=path, module=module, namespace=namespace,
                        git_blob=runner.git_blob(raw), sha256=runner.sha256(raw),
                        public_theorems=public, private_theorems=private,
                        imports=runner.imports_of(code)))
    runner.require([(s["path"], s["module"], s["namespace"]) for s in sources]
                   == runner.MODULES, "ordered module manifest differs")
    app_contract = (ROOT / runner.APPLICATION_CONTRACT_PATH).read_bytes()
    runner.require(app_contract == committed(runner.APPLICATION_CONTRACT_PATH),
                   "application contract differs from immutable source checkpoint")
    runner.require(app_contract == runner.APPLICATION_CONTRACT.encode(),
                   "standalone application contract changed; review and update runner")
    runner.require(runner.sha256(runner.NUMERICAL_CONTRACT.encode()) == numerical["contract_sha256"]
                   and runner.sha256(runner.PRODUCT_CONTRACT.encode()) == product["contract_sha256"],
                   "original independent contract changed")
    input_paths = set(runner.BASELINE_FILES) | {
        runner.APPLICATION_CONTRACT_PATH, runner.PACKET + "/make_request.py",
        ".github/workflows/sun-product-application-08fc.yml",
    }
    names = [name for s in sources for name in s["public_theorems"]] + runner.CONTRACT_NAMES
    runner.require(len(names) == len(set(names)) == 338, "public audit census differs")
    request = dict(
        session=runner.SESSION, registered_problem_solved=False,
        formal=runner.FORMAL, mathlib=runner.MATHLIB,
        source_checkpoint=runner.SOURCE_CHECKPOINT,
        contract_sha256=runner.sha256(runner.CONTRACT.encode()),
        inputs={p: binding((ROOT / p).read_bytes()) for p in sorted(input_paths)},
        sources=sources, audit_names=names,
    )
    encoded = (json.dumps(request, indent=2) + "\n").encode()
    digest = hashlib.sha256(encoded).hexdigest()
    request_path = PACKET / "request.json"
    if args.check:
        runner.require(request_path.read_bytes() == encoded, "request bytes are stale")
        runner.require(runner.REQUEST_SHA256 == digest, "runner request digest is stale")
    else:
        request_path.write_bytes(encoded)
        original = RUNNER.read_text()
        updated, count = re.subn(r'^REQUEST_SHA256 = "[^"]*"$',
                                'REQUEST_SHA256 = "' + digest + '"', original, flags=re.M)
        runner.require(count == 1, "request digest assignment is ambiguous")
        RUNNER.write_text(updated)
    print(json.dumps({"source_modules": len(sources), "original_modules": 48,
                      "public_theorems": len(names) - len(runner.CONTRACT_NAMES),
                      "private_theorems": sum(len(s["private_theorems"]) for s in sources),
                      "contracts": len(runner.CONTRACT_NAMES), "audit_names": len(names),
                      "request_sha256": digest, "mode": "check" if args.check else "refresh"}))


if __name__ == "__main__":
    main()
