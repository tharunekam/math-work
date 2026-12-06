#!/usr/bin/env python3
"""Compare pinned, raw Lean module receipts with a registered W390 source tree.

Usage: python3 registered_receipt_reuse.py SOURCE_DIR RECEIPT.json [RECEIPT.json ...]
Each receipt must come from an independently authenticated run and archive.
This check determines source-level proof coverage and never loads a cached .olean.
"""

import argparse
import hashlib
import json
from pathlib import Path
import re

FORMAL = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
LEAN = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
ALLOWED = {"propext", "Quot.sound", "Classical.choice"}


def digest(data):
    return hashlib.sha256(data).hexdigest()


def load_json(path):
    return json.loads(path.read_bytes())


def current_graph(source):
    binding = load_json(source / "candidate-binding.json")["modules"]
    audits = load_json(source / "helpers.json")
    graph = {}
    for name, expected in binding.items():
        data = (source / (name + ".lean")).read_bytes()
        if digest(data) != expected:
            raise ValueError(f"source digest mismatch: {name}")
        imports = [line[7:].strip() for line in data.decode("utf-8").splitlines()
                   if line.startswith("import ")]
        deps = [entry for entry in imports if entry.startswith("W390")]
        if any(entry not in binding for entry in deps):
            raise ValueError(f"missing registered dependency: {name}")
        graph[name] = (expected, audits[name + ".lean"], deps)
    return graph


def approved_audit(output, names):
    lines = re.sub(r"\n[ \t]+", " ", output).splitlines()
    if len(lines) != len(names):
        return False
    for line, name in zip(lines, names):
        if line == f"'{name}' does not depend on any axioms":
            continue
        match = re.fullmatch(re.escape(f"'{name}' depends on axioms: ") + r"\[([^\]]*)\]", line)
        if not match or not set(match[1].split(", ")) <= ALLOWED:
            return False
    return True


def coverage(graph, receipt):
    lean = receipt["lean"]
    if (receipt["formal_conjectures"] != FORMAL or receipt["mathlib"] != MATHLIB or lean["exit"] != 0
            or "version 4.33.1," not in lean["output"] or f"commit {LEAN}," not in lean["output"]):
        raise ValueError("toolchain mismatch")
    certificates = {}
    visiting = set()

    def chain(name):
        if name in certificates:
            return certificates[name]
        if name in visiting:
            raise ValueError("cyclic dependency")
        visiting.add(name)
        sha, names, deps = graph[name]
        records = receipt["files"]
        file = name + ".lean"
        record = records.get(file, {})
        compiler = record.get("compile", {})
        auditor = record.get("audit", {})
        self_ok = (
            record.get("passed") is True and record.get("sha256") == sha
            and compiler.get("exit") == 0 and isinstance(compiler.get("output"), str)
            and compiler["output"].strip() == ""
            and file in compiler.get("command", []) and auditor.get("exit") == 0
            and approved_audit(auditor.get("output", ""), names)
        )
        children = [chain(dep) for dep in deps]
        key = digest(json.dumps([sha, names, [c["input_key"] for c in children]]).encode())
        # Requiring clean audits throughout the closure is stronger than comparing just
        # the local .lean hash or trusting this module's passed Boolean.
        result = {"input_key": key, "clean": self_ok and all(c["clean"] for c in children)}
        visiting.remove(name)
        certificates[name] = result
        return result

    return {name: item["input_key"] for name in graph if (item := chain(name))["clean"]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("receipts", type=Path, nargs="+")
    args = parser.parse_args()
    graph = current_graph(args.source)
    checked = {}
    for path in args.receipts:
        data = path.read_bytes()
        receipt = json.loads(data)
        checked[digest(data)] = {"worker": receipt["commit"], "clean": coverage(graph, receipt)}
    print(json.dumps(checked, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
