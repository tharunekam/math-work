#!/usr/bin/env python3
"""Freeze exact numerical sources; creates no active selector or workflow."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess

PREFIX = "verification/erdos128/session-82f0/"
FILES = [
    "search/recursive_sos.py", "search/recursive_complete.py", "search/complete_candidates.py",
    "inputs/rlt_search.py", "inputs/verify_rlt.py", "inputs/verify.py",
    "inputs/d1-alternate-heavy/alpha-71-200.json",
    "review/rational-squares/verify_rlt_squares.py",
    "review/rational-squares/verify.py",
    "review/rational-squares/independent_square_review.py",
]
p = argparse.ArgumentParser()
p.add_argument("--repository", required=True)
p.add_argument("--source-commit", required=True)
p.add_argument("--output", required=True)
args = p.parse_args()
if not re.fullmatch("[0-9a-f]{40}", args.source_commit):
    raise ValueError("Source commit must be a full immutable SHA")
out = Path(args.output)
if out.exists():
    raise ValueError("Refuse to replace a frozen request")
rows = []
for name in FILES:
    path = PREFIX + name
    data = subprocess.check_output(["git", "show", args.source_commit + ":" + path],
                                   cwd=args.repository)
    rows.append({"path": path, "bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(),
                 "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()})
req = {
    "schema_version": 1, "kind": "E128_BOUNDED_Q_SEARCH",
    "source_commit": args.source_commit, "files": rows,
    "entrypoint": PREFIX + "search/recursive_sos.py",
    "alpha": "2/5", "mask": 24574, "heavy": [1,2,3,4,5,6,7,9],
    "node_limit": 2000, "time_limit_seconds": 2700, "max_depth": 64,
    "split_mode": "dual-capacity",
    "thread_limits": {"OPENBLAS_NUM_THREADS": "1", "OMP_NUM_THREADS": "1"},
    "packages": {"numpy":"2.3.5","scipy":"1.17.0","sympy":"1.14.0","mpmath":"1.3.0"},
    "validators": [
        {"name":"original-extended-Fraction-q-verifier",
         "path":PREFIX+"review/rational-squares/verify_rlt_squares.py",
         "arguments":["--certificate","{packet}","--mask","24574","--heavy","1,2,3,4,5,6,7,9","--alpha","2/5"]},
        {"name":"independent-rational-square-review",
         "path":PREFIX+"review/rational-squares/independent_square_review.py",
         "arguments":["{packet}"]},
    ],
    "activation": "PENDING_ROOT_REVIEW; do not duplicate a concurrent identical local search",
    "lean_verdict": None, "registered_stock_verdict": None,
}
out.parent.mkdir(parents=True, exist_ok=True)
data = (json.dumps(req, indent=2, sort_keys=True)+"\n").encode()
out.write_bytes(data)
print(json.dumps({"path":str(out),"bytes":len(data),"sha256":hashlib.sha256(data).hexdigest()}))
