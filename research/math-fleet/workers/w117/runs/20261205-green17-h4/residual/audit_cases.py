"""Check cumulative W117 refutations against the W02 CNF and each ledger guard."""
import argparse
import gzip
import hashlib
import json
from pathlib import Path

from residual_rup import read_inputs, replay


def audit(root):
    database, ledger, open_ids = read_inputs(root / "inputs")
    certs = root / "certificates"
    checked = set()
    totals = {"steps": 0, "hints": 0}
    digest = hashlib.sha256()

    def verify(row):
        k = row["ledger_index"]
        if type(k) is not int or k not in open_ids or k in checked:
            raise ValueError(f"unexpected or repeated frozen ledger index {k}")
        if row["original_clauses"] != len(database) or row["cube"] != ledger[k]["cube"]:
            raise ValueError(f"incorrect original guard or formula size at {k}")
        replay(database, row["cube"], row["steps"])
        checked.add(k)
        totals["steps"] += len(row["steps"])
        totals["hints"] += sum(len(hints) for _, hints in row["steps"])
        digest.update((json.dumps(row, separators=(",", ":"), sort_keys=True) + "\n").encode())

    for receipt in sorted(certs.glob("batch-*-receipt.json")):
        summary = json.loads(receipt.read_bytes())
        path = receipt.with_name(receipt.name.replace("-receipt", ""))
        raw = path.read_bytes() if path.is_file() else gzip.decompress(path.with_suffix(".json.gz").read_bytes())
        if hashlib.sha256(raw).hexdigest() != summary["certificates_sha256"]:
            raise ValueError(f"bad certificate digest at {path}")
        rows = json.loads(raw)
        if [r["ledger_index"] for r in rows] != summary["checked_ids"]:
            raise ValueError(f"bad index list in {receipt}")
        for row in rows:
            verify(row)
    singles = sorted((certs/"solver").glob("case-*.json.gz"))
    for path in singles:
        row = json.loads(gzip.decompress(path.read_bytes()))
        if path.name != f"case-{row['ledger_index']:03d}.json.gz":
            raise ValueError(f"misnamed case {path}")
        verify(row)
    return {"original_unresolved": len(open_ids), "newly_refuted": len(checked),
            "outstanding_in_this_cover": len(open_ids - checked), "open_outer_cubes": 2,
            "verified_ids": sorted(checked), "outstanding_ids": sorted(open_ids - checked),
            "trace_digest": digest.hexdigest(), **totals, "whole_h4_proved": False}


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--root", type=Path, default=Path(__file__).resolve().parent)
    print(json.dumps(audit(parser.parse_args().root), indent=2))
