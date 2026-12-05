"""Validate and collect newly issued certificates from the fixed W02 frontier."""
import argparse
import hashlib
import json
from pathlib import Path

from residual_rup import read_inputs, replay


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--root", type=Path, default=Path("."))
    parser.add_argument("--proofs", type=Path, required=True)
    parser.add_argument("--previous", type=Path, nargs="*", default=[])
    parser.add_argument("--batch", type=Path, required=True)
    parser.add_argument("--receipt", type=Path, required=True)
    args = parser.parse_args()
    clauses, ledger, original = read_inputs(args.root)
    remaining = set(original)
    for previous in args.previous:
        for row in json.loads(previous.read_bytes()):
            remaining.remove(row["ledger_index"])
    rows = []
    for path in sorted(args.proofs.glob("case-*.json")):
        row = json.loads(path.read_bytes())
        k = row["ledger_index"]
        assert k in original and row["cube"] == ledger[k]["cube"]
        assert row["original_clauses"] == len(clauses)
        if k not in remaining:
            continue
        replay(clauses, row["cube"], row["steps"])
        remaining.remove(k)
        rows.append(row)
    data = (json.dumps(rows, separators=(",", ":")) + "\n").encode()
    args.batch.write_bytes(data)
    receipt = {
        "checked_ids": [r["ledger_index"] for r in rows],
        "accepted": len(rows), "original_outstanding": len(original),
        "residual_count_after_this_batch": len(remaining), "open_outer_cubes": 2,
        "formula_sha256": hashlib.sha256((args.root / "formula.cnf").read_bytes()).hexdigest(),
        "ledger_sha256": hashlib.sha256((args.root / "ledger.json").read_bytes()).hexdigest(),
        "certificates_sha256": hashlib.sha256(data).hexdigest(),
        "steps": sum(len(r["steps"]) for r in rows),
        "hints": sum(len(h) for r in rows for _, h in r["steps"]),
        "validator": "Ordered RUP replay against original clauses and exact frozen guard",
        "root_proved": False
    }
    args.receipt.write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps(receipt))


if __name__ == "__main__":
    main()
