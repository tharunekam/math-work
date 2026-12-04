"""Compare immutable source-bound v9 results with ExactGridModel outputs.

Select nodes from the frozen 100,000-node High archive, with seed-independent
coverage of both brief and long cutoffs, branching nodes, and N=U leaves.
Read only the sealed archive, not the evolving run directory. Record child
lists as well as cutoffs so the comparison identifies certificate equality.
"""
import collections
import hashlib
import io
import json
import math
from pathlib import Path
import tarfile
import time

import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'generator'))
from durable_sharp_v9_residue import Model
from quantized_cutoff_exact import ExactGridModel
from candidate_window_v9 import WindowModel

BASE = Path(__file__).resolve().parents[1] / "generator"
RAW = "generator/runs_v9/high_1155_100k"


def sha(b):
    return hashlib.sha256(b).hexdigest()


def canon(x):
    return json.dumps(x, separators=(",", ":"), sort_keys=True).encode()


def main():
    manifest_path = BASE / "v9_100000.manifest.json"
    mf = json.loads(manifest_path.read_text())
    archive = BASE / "v9_high_100000.tar.gz"
    frozen = {p["path"]: p["sha256"] for p in mf["durable_files"]}
    assert sha(archive.read_bytes()) == frozen["generator/" + archive.name]
    for p in ("durable_sharp_v9_residue.py", "residue_potentials.json"):
        assert sha((BASE / p).read_bytes()) == frozen["generator/" + p]
    assert sha((BASE / "sharp_model_base.py").read_bytes()) == "4dae422916931f1799a274e513c531050232d1b18abebaeaaf708bf164d482d5"
    assert sha((BASE / "SevenArith.snapshot.lean").read_bytes()) == "903c29a0f3047e1295ccec8a77cdf97b0ff11210d577a925085e5d60d76d0adf"
    members = {p["path"]: p["sha256"] for p in mf["archive_members"]}
    rows = {}
    checkpoint = None
    with tarfile.open(archive, "r:gz") as tf:
        for m in tf:
            if not (m.name.endswith("/checkpoint.json") or "/chunks/sealed" in m.name):
                continue
            b = tf.extractfile(m).read()
            assert sha(b) == members[m.name]
            if m.name.endswith("/checkpoint.json"):
                checkpoint = json.loads(b)
            else:
                for line in io.BytesIO(b):
                    row = json.loads(line)
                    assert row["id"] not in rows
                    rows[row["id"]] = row
    assert checkpoint["entered_nodes"] == 100000
    assert len(rows) == checkpoint["closed_nodes"]
    pending = {f["id"]: f for f in checkpoint["frames"]}
    take = set()
    groups = collections.defaultdict(list)
    for r in rows.values():
        groups[(r["U"].bit_length() // 8, bool(r["children"]), r["N"] == r["U"])].append(r["id"])
    # Uniform preorder spacing protects against repeatedly sampling just one
    # large branch. Include a second stratified sample for rare categories.
    ordered = sorted(rows)
    take.update(ordered[i * (len(ordered) - 1) // 1535] for i in range(1536))
    for ids in groups.values():
        ids.sort()
        take.update(ids[i * (len(ids) - 1) // 31] for i in range(32))
    take.update(r["id"] for r in sorted(rows.values(), key=lambda x: -len(x["children"]))[:32])
    take.update(r["id"] for r in sorted(rows.values(), key=lambda x: -x["subtree_nodes"])[:32])
    inputs, expected = [], []
    for rid in sorted(take):
        r = rows[rid]
        path, current = [], r
        while current["parent"] is not None:
            path.append(current["incoming_prime"])
            pid = current["parent"]
            current = rows[pid] if pid in rows else pending[pid]
        X = path + [23, 137, 547]
        inputs.append((rid, X, r["N"]))
        expected.append([rid, r["U"], r["V"], [p for p, _ in r["children"]]])
    arith = (BASE / "SevenArith.snapshot.lean").read_text()
    report = {
        "scope": "Untrusted generator-output equivalence sample; no complete tree or Lean theorem",
        "lean_verified": False, "manifest_sha256": sha(manifest_path.read_bytes()),
        "archive_sha256": sha(archive.read_bytes()), "config": checkpoint["config"],
        "source_sha256": {p: sha((BASE / p).read_bytes()) for p in
                           ("durable_sharp_v9_residue.py", "quantized_cutoff_exact.py",
                            "validate_exact_grid.py", "sharp_model_base.py",
                            "SevenArith.snapshot.lean", "residue_potentials.json")},
        "sample_size": len(take), "input_sha256": sha(canon(inputs)),
        "expected_outputs_sha256": sha(canon(expected)),
        "sample_profile": {
            "branching_nodes": sum(bool(z[-1]) for z in expected),
            "zero_delta_nodes": sum(i[2] == o[1] for i, o in zip(inputs, expected)),
            "smallest_cutoff_bits": min(z[1].bit_length() for z in expected),
            "largest_cutoff_bits": max(z[1].bit_length() for z in expected),
            "largest_branching": max(len(z[-1]) for z in expected),
            "smallest_depth": min(len(i[1]) - 3 for i in inputs),
            "largest_depth": max(len(i[1]) - 3 for i in inputs),
        }, "runs": {},
    }
    for name, cls in (("early_same_grid", ExactGridModel), ("indexed_window", WindowModel)):
        model = cls("high", arith, 2**21, 7, 16, 8, True, True, mersenne_odd_tail=True,
                    mersenne_window=True, reserved_none=True, residue_modulus=1155)
        actual, mismatch = [], []
        started = time.monotonic()
        for (rid, X, N), exp in zip(inputs, expected):
            params = model.params(X)
            S, Z, O, _ = params
            U, V = model.cutoff(X, params, N)
            known = {p for p in X if N <= p}
            primes = [p for p in model.range_candidates(X, O, S, N, U)
                      if not model.skip(p, known, S, Z)]
            if isinstance(model, WindowModel):
                assert model.live_children(N, U) == primes
            row = [rid, U, V, primes]
            actual.append(row)
            if row != exp:
                mismatch.append({"expected": exp, "actual": row, "X": X, "N": N})
        report["runs"][name] = {
            "seconds": time.monotonic() - started, "sharp_calls": model.tested,
            "range_candidates": model.candidates, "outputs_sha256": sha(canon(actual)),
            "mismatch_count": len(mismatch), "first_ten_mismatches": mismatch[:10],
        }
    report["pass"] = all(r["mismatch_count"] == 0 for r in report["runs"].values())
    report["indexed_source_sha256"] = sha((Path(__file__).parent / "candidate_window_v9.py").read_bytes())
    out = Path(__file__).parent / "candidate_window_v9.receipt.json"
    assert not out.exists()
    out.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({"size":report["sample_size"],"pass":report["pass"],"runs":report["runs"]},indent=2))
    if not report["pass"]:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
