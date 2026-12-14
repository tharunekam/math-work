#!/usr/bin/env python3
"""Freeze one committed D2 proof packet and its independent theorem contract."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
from common import binding, write_json
from schema import HERE, OWNED, HEX40, byte_binding, build_contract, borrowed_dependencies, originals, safe_path, source_gate, validate_request


def git(repo, *args):
    p = subprocess.run(["git", "-C", str(repo), *args], stdout=subprocess.PIPE,
                       stderr=subprocess.PIPE, timeout=120)
    if p.returncode:
        raise RuntimeError(p.stderr.decode(errors="replace"))
    return p.stdout


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repository", required=True, type=Path)
    parser.add_argument("--source-commit", required=True)
    parser.add_argument("--spec", required=True, help="Owned JSON specification already in source_commit")
    parser.add_argument("--output", required=True, type=Path)
    args = parser.parse_args()
    repo, out = args.repository.resolve(), args.output.resolve()
    if out.exists() or out.with_suffix(".expected.lean").exists():
        raise ValueError("Refuse to overwrite a frozen request or contract")
    if not HEX40.fullmatch(args.source_commit):
        raise ValueError("Immutable 40-hex source commit required")
    if git(repo, "rev-parse", args.source_commit + "^{commit}").decode().strip() != args.source_commit:
        raise ValueError("Source commit mismatch")
    if not safe_path(args.spec).startswith(OWNED[1]):
        raise ValueError("Specification is outside this session's evidence directory")
    spec_bytes = git(repo, "show", args.source_commit + ":" + args.spec)
    spec = json.loads(spec_bytes)
    if spec.get("schema_version") != 1 or not spec.get("modules"):
        raise ValueError("Invalid source specification")
    fixed = originals()
    borrowed, borrowed_theorems = borrowed_dependencies(spec)
    modules, available = [], set()
    for entry in fixed + borrowed + spec["modules"]:
        path, module = safe_path(entry["path"]), entry["module"]
        data = git(repo, "show", args.source_commit + ":" + path)
        actual = byte_binding(data)
        if entry in fixed or entry in borrowed:
            if any(actual[k] != entry[k] for k in actual):
                raise ValueError("Pinned immutable source bytes changed: " + path)
            if entry in borrowed:
                source_gate(data, available, path)
            row = entry
        else:
            source_gate(data, available, path)
            row = {"module": module, "path": path, **actual}
        modules.append(row)
        available.add(module)
    data_paths = [args.spec] + spec.get("data", [])
    support_content = None
    if spec["mode"] == "support_lemma":
        path = safe_path(spec["contract_path"])
        if not path.startswith(OWNED[1]):
            raise ValueError("Support contract is outside the owned evidence directory")
        data_paths.append(path)
        support_content = git(repo, "show", args.source_commit + ":" + path).decode()
    data_rows = []
    for path in dict.fromkeys(data_paths):
        path = safe_path(path)
        if not path.startswith(OWNED):
            raise ValueError("Data path is outside the owned packet")
        data_rows.append({"path": path, **byte_binding(git(repo, "show", args.source_commit + ":" + path))})
    request = {
        "schema_version": 1, "kind": "E128_D2_46FB",
        "session_id": "sess-20261214-0605-46fb", "source_commit": args.source_commit,
        "source_tree": git(repo, "rev-parse", args.source_commit + "^{tree}").decode().strip(),
        "spec_path": args.spec, "spec": spec, "modules": modules, "data": data_rows,
        "pins": binding(HERE / "pins.json"), "original_inputs": binding(HERE / "originals.json"),
        "theorems": spec["theorems"], "contract": build_contract(spec, support_content),
        "compile_timeout_seconds": spec.get("compile_timeout_seconds", 1200),
        "kernel_timeout_seconds": spec.get("kernel_timeout_seconds", 900),
        "total_timeout_seconds": spec.get("total_timeout_seconds", 10800),
        "registered_stock_verdict": None,
    }
    if borrowed:
        request.update(dependency_profile=spec["dependency_profile"],
                       borrowed_theorems=borrowed_theorems,
                       compact14_inputs=binding(HERE / "compact14.json"))
    validate_request(request)
    out.parent.mkdir(parents=True, exist_ok=True)
    write_json(out, request)
    out.with_suffix(".expected.lean").write_text(request["contract"]["content"])
    print(json.dumps({"request": str(out), **binding(out), "source_commit": args.source_commit,
                      "mode": spec["mode"], "modules": len(modules),
                      "named_targets": len(request["theorems"]) + len(request["contract"]["theorems"]) + len(request.get("borrowed_theorems", [])),
                      "Lean_acceptance": False}, indent=2))


if __name__ == "__main__":
    main()
