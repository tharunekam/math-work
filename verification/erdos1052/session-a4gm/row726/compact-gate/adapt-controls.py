#!/usr/bin/env python3
"""Reproduce the inactive row726 controls from immutable original row721 bytes.
No Lean process, network request, source editing, or Git mutation is performed.
"""
from __future__ import annotations
import argparse
import hashlib
import json
from pathlib import Path
import re


def digest(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest()}


def transform(text, changes, inverse=False):
    pairs = [(x["to"], x["from"]) if inverse else (x["from"], x["to"]) for x in changes]
    if not pairs:
        return text
    assert len({a for a, _ in pairs}) == len(pairs)
    mapping = dict(pairs)
    counts = {a: 0 for a, _ in pairs}
    pattern = re.compile("|".join(re.escape(a) for a, _ in sorted(pairs, key=lambda x: -len(x[0]))))
    def replace(match):
        key = match.group(0)
        counts[key] += 1
        return mapping[key]
    result = pattern.sub(replace, text)
    for item, (key, _) in zip(changes, pairs):
        assert counts[key] == item["count"], ("substitution count", key, counts[key])
    return result


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--baseline", required=True, type=Path)
    ap.add_argument("--out", required=True, type=Path)
    args = ap.parse_args()
    spec = json.loads((Path(__file__).parent / "adaptation-spec.json").read_text())
    assert not args.out.exists(), "output must be a new isolated directory"
    outputs = {}
    results = []
    for name, item in spec["files"].items():
        assert "/" not in name and name not in (".", "..")
        raw = (args.baseline / name).read_bytes()
        assert digest(raw) == item["baseline"], ("baseline changed", name)
        result = transform(raw.decode(), item["changes"]).encode()
        assert digest(result) == item["result"], ("derived bytes changed", name)
        assert transform(result.decode(), item["changes"], inverse=True).encode() == raw
        outputs[name] = result
        results.append({"file": name, **digest(result), "inverse_matches": True})
    args.out.mkdir(parents=True)
    for name, raw in outputs.items():
        (args.out / name).write_bytes(raw)
    print(json.dumps({"status": "EXACT_REPRODUCTION_AND_INVERSE_PASS",
                      "session_id": spec["session_id"], "claim_commit": spec["claim_commit"],
                      "proof_executed": False, "files": results}, indent=2))


if __name__ == "__main__":
    main()
