"""Bind the upstream and contributor-fork tree reads to the original public batch census."""
import argparse
import csv
import hashlib
import json
import lzma
from pathlib import Path
import re

from audit_open_batch_trees import NEEDLES, write

def build(census, evidence, out):
    snapshot = hashlib.sha256(census.read_bytes()).hexdigest()
    with census.open() as f:
        expected = {int(row["pr"]) for row in csv.DictReader(f, delimiter="\t")}
    primary = {}
    for line in (evidence / "pr-heads.jsonl").read_bytes().splitlines():
        row = json.loads(line)
        n = row["pr"]
        if n in primary or row["census"] != snapshot:
            raise ValueError("conflicting or unrelated primary receipt")
        primary[n] = row
    fork = json.loads((evidence / "recovered-heads.json").read_bytes())
    combined = dict(primary)
    for key, row in fork.items():
        n = int(key)
        if n != row["pr"] or n in combined:
            raise ValueError("unadvertised fork does not match pending PR")
        combined[n] = row
    objects = {}
    for n, row in combined.items():
        if n not in expected or not re.fullmatch("[a-f0-9]{40}", row["head"]):
            raise ValueError("unknown PR or incorrect Git head")
        if set(row["dirs"]) - {"proofs", "reductions"}:
            raise ValueError("unexpected source directory")
        for directory, oid in row["dirs"].items():
            if not re.fullmatch("[a-f0-9]{40}", oid):
                raise ValueError("incorrect directory digest")
            matches = {path.split("/",1)[1]: h for path,h in row["matches"].items() if path.startswith(directory+"/")}
            if any(not any(p.encode().startswith(needle) for needle in NEEDLES) for p in matches):
                raise ValueError("mismatched theorem-family prefix")
            if oid in objects and objects[oid] != matches:
                raise ValueError("identical Git trees gave different results")
            objects[oid] = matches
    encoded = b"".join((json.dumps({"pr": n, "head": r["head"], "dirs": r["dirs"], "matches": r["matches"],
                    **({"fork": r["repository"]} if str(n) in fork else {})}, sort_keys=True,
                    separators=(",",":")) + "\n").encode() for n,r in sorted(combined.items()))
    out.mkdir(exist_ok=True, parents=True)
    packed = out / "scanned-heads.jsonl.xz"
    packed.write_bytes(lzma.compress(encoded, preset=6))
    digest = lambda b: hashlib.sha256(b).hexdigest()
    result = {"census_sha256": snapshot, "census_prs": len(expected),
              "whole_snapshot_inspected": set(combined) == expected,
              "actual_upstream_pr_head_trees": len(primary), "actual_contributor_fork_head_trees": len(fork),
              "total_verified_PR_heads": len(combined), "distinct_source_directory_trees": len(objects),
              "matching_prs": {str(n): row["matches"] for n,row in combined.items() if row["matches"]},
              "not_yet_inspected": len(expected - combined.keys()), "target_prefixes": [p.decode() for p in NEEDLES],
              "compressed_head_ledger_sha256": digest(packed.read_bytes()), "head_ledger_sha256": digest(encoded)}
    write(out / "coverage.json", result)
    return result
if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for param in ("census","evidence","output"):
        p.add_argument(param, type=Path)
    q = p.parse_args()
    print(json.dumps(build(q.census,q.evidence,q.output), indent=2))
