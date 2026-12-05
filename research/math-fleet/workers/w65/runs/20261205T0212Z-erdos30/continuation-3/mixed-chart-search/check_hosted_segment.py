"""Authenticate the hosted ZIP and independently replay every row, without extraction."""

import argparse
import hashlib
import json
from collections import Counter
from pathlib import Path
from zipfile import ZipFile

from verify import verify_row


def replay(zip_path, metadata):
    with zip_path.open("rb") as source:
        digest = hashlib.file_digest(source, "sha256").hexdigest()
    assert "sha256:"+digest == metadata["artifact_digest"]
    first, size, q = (metadata[k] for k in ["first","size","q"])
    with ZipFile(zip_path) as bundle:
        assert sorted(bundle.namelist()) == ["SHA256SUMS","receipt.json","source-commit.txt","witnesses.jsonl"]
        assert bundle.read("source-commit.txt").decode().strip() == metadata["source_commit"]
        checks = {}
        for line in bundle.read("SHA256SUMS").decode().splitlines():
            sha, name = line.split()
            checks[Path(name).name] = sha
        raw = bundle.read("receipt.json")
        assert hashlib.sha256(raw).hexdigest() == checks["receipt.json"]
        receipt = json.loads(raw)
        group, = receipt["groups"]
        assert receipt["verified_trials"] == group["trials"] == size
        assert (group["q"],group["seed"],group["sweeps"]) == (q,650030,2048)
        hist = Counter()
        total = 0
        stream_hash = hashlib.sha256()
        best = None
        best_counts = None
        with bundle.open("witnesses.jsonl") as rows:
            for i,line in enumerate(rows,first):
                stream_hash.update(line)
                row = json.loads(line)
                assert (row["trial"],row["q"],row["seed"],row["sweeps"]) == (i,q,650030,2048)
                counts = verify_row(row)
                hist[str(row["count"])] += 1
                total += row["add_attempts"]
                if best is None or row["count"] > best["count"]:
                    best, best_counts = row,list(counts)
        assert stream_hash.hexdigest() == checks["witnesses.jsonl"]
        assert sum(hist.values()) == size and hist == group["histogram"]
        assert total == group["add_attempts"] and best == group["best"] and best_counts == group["best_chart_counts"]
    return {**metadata,"archive_sha256":digest,"members_sha256":checks,
            "hosted_receipt":receipt,"independent_replay":"all source memberships, pair sums and trial IDs passed"}


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("zip", type=Path)
    cli.add_argument("metadata", type=Path)
    cli.add_argument("output", type=Path)
    args = cli.parse_args()
    report = replay(args.zip,json.loads(args.metadata.read_text()))
    args.output.write_text(json.dumps(report,indent=2)+"\n")
