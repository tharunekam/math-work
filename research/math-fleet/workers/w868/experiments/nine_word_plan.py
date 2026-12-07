#!/usr/bin/env python3
"""Plan contiguous, bounded Lean batches from immutable certificate records.

All scores represent a provisional timing model, never a theorem or a
completed compiler check. This script generates no Lean and launches no jobs.
"""
from __future__ import annotations

import argparse
import gzip
import hashlib
import json
from pathlib import Path


CERTIFICATE = "8cfeeee9ece3ead3c4d57131fb30313cbef23c13c1f624de5ca9f1b7dc589abf"
CORES = "a094c28ddb94931121ca6c6d98e81a22c6e84c12eb29817b1b447dbdc4cba3a9"
TOTAL = 14664
RATES = dict(base=351, W=916, weighted_entry=214, P=3000, additional_C=1200)


def exact(path: Path, checksum: str) -> bytes:
    data = path.read_bytes()
    if hashlib.sha256(data).hexdigest() != checksum:
        raise ValueError("Unexpected input SHA-256: " + str(path))
    return data


def costs(record: dict) -> tuple[int, int, int, int]:
    counts = {"C": 0, "W": 0, "P": 0, "entries": 0}

    def walk(node: list) -> None:
        tag = node[0]
        if tag not in ("C", "W", "P"):
            raise ValueError("Unknown certificate constructor")
        counts[tag] += 1
        if tag == "W":
            counts["entries"] += len(node[3])
        elif tag == "P":
            for _, child in node[2]:
                walk(child)

    for root in record["colours"]:
        walk(root)
    score = (RATES["base"] + RATES["W"] * counts["W"]
             + RATES["weighted_entry"] * counts["entries"] + RATES["P"] * counts["P"]
             + RATES["additional_C"] * (counts["C"] - 1))
    return score, counts["entries"], counts["W"], counts["P"]


def plan(records: list[dict], target_ms: int, max_cores: int, heavy_ms: int) -> dict:
    batches = []
    cells = []
    start = 0

    def flush() -> None:
        nonlocal start
        if not cells:
            return
        n = len(cells)
        batches.append({
            "start": start, "stop": start + n, "count": n,
            "score_ms": sum(cell[0] for cell in cells),
            "weighted_entries": sum(cell[1] for cell in cells),
            "weighted_nodes": sum(cell[2] for cell in cells),
            "pivot_nodes": sum(cell[3] for cell in cells),
            "isolated_heavy_pivot": n == 1 and cells[0][3] > 0 and cells[0][0] >= heavy_ms,
        })
        start += n
        cells.clear()

    for record in records:
        cell = costs(record)
        score, _, _, pivots = cell
        if pivots and score >= heavy_ms:
            flush()
            cells.append(cell)
            flush()
            continue
        if cells and (len(cells) >= max_cores or sum(c[0] for c in cells) + score > target_ms):
            flush()
        cells.append(cell)
    flush()
    if start != TOTAL or any(not 1 <= row["count"] <= max_cores for row in batches):
        raise ValueError("Generated intervals do not cover the complete table")
    return {
        "schema_version": 1, "status": "PLANNING_NOT_KERNEL_VERIFICATION",
        "data_sha256": CERTIFICATE, "table_sha256": CORES,
        "units": "planning milliseconds; no runtime guarantee",
        "max_cores": max_cores, "target_score": target_ms, "heavy_pivot_score": heavy_ms,
        "coefficients": RATES, "intervals": batches,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path)
    parser.add_argument("cores", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--target-ms", type=int, default=150000)
    parser.add_argument("--max-cores", type=int, default=32)
    parser.add_argument("--heavy-pivot-ms", type=int, default=60000)
    args = parser.parse_args()
    if not 1 <= args.max_cores <= 32 or min(args.target_ms, args.heavy_pivot_ms) <= 0:
        parser.error("Use positive target/threshold and 1 to 32 cores per batch")
    records = [json.loads(line) for line in gzip.decompress(exact(args.certificate, CERTIFICATE)).splitlines()]
    cores = json.loads(exact(args.cores, CORES))
    if len(cores) != TOTAL or cores != sorted(set(cores)) or [r["core"] for r in records] != cores:
        raise ValueError("Certificate rows differ from the exact ordered table")
    out = plan(records, args.target_ms, args.max_cores, args.heavy_pivot_ms)
    data = (json.dumps(out, ensure_ascii=False, separators=(",", ":")) + "\n").encode("utf-8")
    args.output.parent.mkdir(parents=True, exist_ok=True)
    with args.output.open("xb") as handle:
        handle.write(data)
    print(json.dumps({"status": out["status"], "batches": len(out["intervals"]),
                      "sha256": hashlib.sha256(data).hexdigest(), "bytes": len(data)}))


if __name__ == "__main__":
    main()
