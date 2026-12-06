"""Verify the complete selected public bank in resumable, SHA-pinned intervals."""
import argparse
import gzip
import hashlib
import json
import time
from collections import Counter
from pathlib import Path

from verify_integer_hitting_bank import check


def file_digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def write_atomic(path, record):
    pending = path.with_suffix(".tmp")
    pending.write_text(json.dumps(record, indent=2) + "\n", encoding="utf-8")
    pending.replace(path)


def verify_block(rows, first, folder, inputs):
    identifier = f"{first:06d}-{first+len(rows):06d}"
    path = folder / (identifier + ".json")
    digest = hashlib.sha256(b"".join(line for line, _ in rows)).hexdigest()
    metadata = {"inputs": inputs, "first": first, "count": len(rows),
                "selected_bytes_sha256": digest}
    if path.exists():
        previous = json.loads(path.read_text(encoding="utf-8"))
        if (any(previous.get(k) != v for k, v in metadata.items())
                or sum(previous["degrees"].values()) != len(rows)
                or previous["result"] != "PASS"):
            raise ValueError("Checkpoint differs from the pinned inputs: " + path.name)
        return previous
    start = time.monotonic()
    degrees = Counter()
    largest = 0
    for _, row in rows:
        bits, degree = check(row)
        degrees[degree] += 1
        largest = max(largest, bits)
    result = {**metadata, "result": "PASS", "degrees": dict(sorted(degrees.items())),
              "max_slot_bits": largest, "elapsed_seconds": round(time.monotonic()-start, 3)}
    write_atomic(path, result)
    print(f"{identifier}: {len(rows)} exact integer identities in {result['elapsed_seconds']}s", flush=True)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bank", type=Path)
    parser.add_argument("sites", type=int)
    parser.add_argument("colours", type=int)
    parser.add_argument("expected", type=int)
    parser.add_argument("sha256")
    parser.add_argument("output", type=Path)
    parser.add_argument("--block", type=int, default=1000)
    args = parser.parse_args()
    if args.block < 1 or args.expected < 1:
        raise ValueError("Expected counts and block size must be positive")
    actual = file_digest(args.bank)
    if actual != args.sha256:
        raise ValueError("Original public bank hash mismatch")
    folder = args.output
    folder.mkdir(exist_ok=True, parents=True)
    inputs = {"sites": args.sites, "colours": args.colours, "input_sha256": actual,
              "checker_sha256": file_digest(Path(__file__).with_name("verify_integer_hitting_bank.py")),
              "driver_sha256": file_digest(Path(__file__))}
    selected = hashlib.sha256()
    rows = []
    receipts = []
    cursor = 0
    with gzip.open(args.bank,"rb") if args.bank.suffix == ".gz" else args.bank.open("rb") as lines:
        for line in lines:
            row = json.loads(line)
            if row["n"] != args.sites or max(row["pattern"])+1 != args.colours:
                continue
            selected.update(line)
            rows.append((line,row))
            if len(rows) == args.block:
                receipts.append(verify_block(rows,cursor,folder,inputs))
                cursor += len(rows)
                rows = []
    if rows:
        receipts.append(verify_block(rows,cursor,folder,inputs))
        cursor += len(rows)
    if cursor != args.expected:
        raise ValueError(f"Expected {args.expected} rows but found {cursor}")
    degrees = Counter()
    for entry in receipts:
        degrees.update({int(k):n for k,n in entry["degrees"].items()})
    record = {"result":"PASS","inputs":inputs,"selected_count":cursor,
              "selected_json_lines_sha256":selected.hexdigest(),
              "degree_histogram":dict(sorted(degrees.items())),
              "max_slot_bits":max(r["max_slot_bits"] for r in receipts),
              "block_count":len(receipts),"verification":"Python exact signed integers",
              "kernel_receipt":False,"blocks":[{k:r[k] for k in
                ("first","count","selected_bytes_sha256","degrees","max_slot_bits")} for r in receipts]}
    write_atomic(folder/"complete.json",record)
    print(f"Complete: {cursor} exact signed-integer identities", flush=True)


if __name__ == "__main__":
    main()
