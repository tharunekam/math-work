#!/usr/bin/env python3
"""Replay the gap-112 composition against a local checkout containing the pinned commit."""
import hashlib
import json
import re
import subprocess
import sys
from pathlib import Path

report = json.loads(Path(__file__).with_name("CLOSURE.json").read_bytes())
stream = sys.argv[1:] == ["--source-stream"]
checkout = sys.argv[1] if len(sys.argv) > 1 and not stream else "."
commit = report["main_commit"]

def need(test, message):
    if not test:
        raise ValueError(message)

def read(path, blob):
    if stream:
        record = json.loads(sys.stdin.buffer.readline())
        need(record["path"] == path, "out-of-order source")
        result = record["content"].encode()
    else:
        result = subprocess.check_output(["git", "-C", checkout, "show", commit + ":" + path])
    object_id = hashlib.sha1(b"blob " + str(len(result)).encode() + b"\0" + result).hexdigest()
    need(object_id == blob, "Git blob mismatch: " + path)
    return result

need(report["repository"] == "tharunekam/open-math-agents", "repository mismatch")
need(report["scope"] == "Green14.W_3_15.R1.H1.R1.H2.R1.H2.R1.H1", "scope mismatch")
parent = report["parent_reduction"]
original = read(parent["path"], parent["git_blob"]).decode()
root_ns = re.search(r"^namespace (OMA\.\S+)$", original, re.M)[1]
root = root_ns + ".H1"
need(root == report["target"] and re.search(r"^def H1 : Prop :=", original, re.M), "root mismatch")

by_target = {}
for row in report["nodes"]:
    path = row["path"]
    raw = read(path, row["git_blob"])
    need(hashlib.sha256(raw).hexdigest() == row["sha256"], "SHA-256 mismatch: " + path)
    text = raw.decode()
    if row["kind"] == "reduction":
        namespace = re.search(r"^namespace (OMA\.\S+)$", text, re.M)[1]
        need(row["module"] == namespace, "wrong namespace: " + path)
        match = re.search(r"^theorem main\s*:\s*([\s\S]*?)\s*:=", text, re.M)
        *parts, target = re.split(r"\s+→\s+", match[1])
        declarations = re.findall(r"^def (H[1-9]\d*)\s*:\s*Prop\s*:=", text, re.M)
        need(parts == declarations, "premise mismatch: " + path)
        premises = [namespace + "." + h for h in parts]
    else:
        need(row["kind"] == "proof" and row["module"] is None, "terminal kind: " + path)
        targets = re.findall(r"^theorem OMA\.solution\s*:\s*(\S+)\s*:=", text, re.M)
        need(len(targets) == 1, "terminal theorem: " + path)
        target, premises = targets[0], []
    imported = re.findall(r"^import (OMAReductions\.\S+)", text, re.M)
    expected_module = target.rsplit(".", 1)[0].replace("OMA.", "OMAReductions.")
    need(expected_module in imported, "missing parent source import: " + path)
    need(target == row["target"] and premises == row["premises"], "source/ledger disagreement: " + path)
    need(target not in by_target, "ambiguous target: " + target)
    by_target[target] = premises

seen = set()
def visit(target, depth):
    need(target in by_target and target not in seen, "missing, repeated or cyclic premise: " + target)
    seen.add(target)
    return max([depth] + [visit(child, depth + 1) for child in by_target[target]])

depth = visit(root, 0)
leaves = sum(not children for children in by_target.values())
edges = sum(len(children) for children in by_target.values())
need(len(seen) == len(by_target) == 75, "unreachable or missing nodes")
need((leaves, edges, depth) == (56, 74, 7), "tree shape mismatch")
print("PASS: 19 reductions, 56 terminal proofs, 74 discharged premises, depth 7")
