"""Resume one strided high-prefix search from its last complete anchor."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import time


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rows", type=Path)
    parser.add_argument("binary", type=Path)
    parser.add_argument("index", type=int)
    parser.add_argument("--resume", type=Path)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--seconds", type=int, default=1020)
    args = parser.parse_args()
    if not 0 <= args.index < 8:
        parser.error("the shard index must lie between zero and seven")
    fingerprint = hashlib.sha256(args.rows.read_bytes()).hexdigest()
    with args.rows.open() as f:
        anchors = sum(row.rsplit(maxsplit=1)[-1] == "1" for row in f)
    metadata = {
        "inputSha256": fingerprint, "anchors": anchors, "firstN": 101, "lastN": 160,
        "maxResidualLabels": 18, "stride": 8, "shard": args.index,
    }
    args.output.mkdir(parents=True, exist_ok=True)
    ledger = args.output / "anchors.tsv"
    start = args.index
    previous = b""
    if args.resume:
        old = json.loads((args.resume / "receipt.json").read_text())
        for key, value in metadata.items():
            if old[key] != value:
                raise ValueError(f"resume metadata differs for {key}")
        previous = (args.resume / "anchors.tsv").read_bytes()
        start = old["nextAnchor"]
        if not args.index <= start or (start - args.index) % 8:
            raise ValueError("invalid previous checkpoint boundary")
    ledger.write_bytes(previous)
    began = time.monotonic()
    exit_status = 0
    if start < anchors:
        with ledger.open("ab") as log:
            cmd = [str(args.binary.resolve()), str(args.rows), "101", "160", "18",
                   str(start), str(anchors), "8"]
            try:
                exit_status = subprocess.run(cmd, stdout=log, timeout=args.seconds).returncode
            except subprocess.TimeoutExpired:
                exit_status = 124
    # Only retain records covered by a complete A-line for this shard.
    committed = []
    pending = []
    expected = args.index
    for line in ledger.read_bytes().splitlines(keepends=True):
        if not line.endswith(b"\n"):
            break
        tag = line[:2]
        if tag == b"R\t":
            pending.append(line)
        elif tag == b"A\t":
            fields = line.rstrip().split(b"\t")
            if len(fields) != 7 or int(fields[1]) != expected:
                raise ValueError("noncontiguous anchor output")
            committed.extend(pending)
            committed.append(line)
            pending.clear()
            expected += 8
        else:
            raise ValueError("unrecognized ledger row")
    ledger.write_bytes(b"".join(committed))
    receipt = {**metadata, "startAnchorThisRun": start, "nextAnchor": expected,
               "secondsThisRun": round(time.monotonic() - began, 3),
               "processExit": exit_status, "complete": expected >= anchors,
               "completedAnchors": (expected - args.index) // 8,
               "projectedRows": sum(row.startswith(b"R\t") for row in committed)}
    (args.output / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps(receipt))
    if exit_status not in (0, 124):
        raise SystemExit(exit_status if exit_status > 0 else 1)
    if exit_status == 0 and not receipt["complete"]:
        raise RuntimeError("solver stopped before its anchor range ended")


if __name__ == "__main__":
    main()
