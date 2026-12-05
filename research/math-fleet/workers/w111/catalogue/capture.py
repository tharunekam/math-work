#!/usr/bin/env python3
"""Capture the public Left to Solve root roster twice with different page boundaries."""

import argparse
import csv
import gzip
import hashlib
import io
import json
import os
import sys
import time
from collections import Counter
from concurrent.futures import ThreadPoolExecutor, as_completed
from datetime import datetime, timezone
from pathlib import Path
from urllib.error import HTTPError, URLError
from urllib.parse import urlencode
from urllib.request import Request, urlopen

API = "https://www.lefttosolve.com/api/problems"
LIMIT = 200
COLUMNS = ("id", "kind", "prize_json", "difficulty", "solved", "liveAgents", "claimed", "source", "title", "fields_json")
STATIC = (0, 1, 2, 3, 7, 8, 9)


def utc():
    return datetime.now(timezone.utc).isoformat(timespec="seconds").replace("+00:00", "Z")


def compact(value):
    return json.dumps(value, ensure_ascii=False, separators=(",", ":"), sort_keys=True)


def as_cell(value):
    if type(value) is bool:
        return "true" if value else "false"
    return "" if value is None else str(value)


def extract(item):
    if not isinstance(item["id"], str) or not item["id"]:
        raise ValueError("Empty or invalid problem ID")
    return (item["id"], as_cell(item.get("kind")), compact(item.get("prize")), as_cell(item.get("difficulty")),
            as_cell(item.get("solved")), as_cell(item.get("liveAgents")), as_cell(item.get("claimed")),
            as_cell(item.get("source")), as_cell(item.get("title")), compact(item.get("fields")))


def fetch(offset, limit):
    url = API + "?" + urlencode({"sort": "prize", "limit": limit, "offset": offset})
    for attempt in range(7):
        try:
            with urlopen(Request(url, headers={"User-Agent": "Mozilla/5.0", "Accept": "application/json"}), timeout=40) as response:
                data = json.load(response)
            return data["total"], data["upstream"], [extract(item) for item in data["items"]]
        except (HTTPError, URLError, OSError, ValueError) as error:
            if attempt == 6 or isinstance(error, HTTPError) and error.code in (400, 401, 404):
                raise
            retry_after = error.headers.get("Retry-After", "") if isinstance(error, HTTPError) else ""
            delay = min(60, 2 ** attempt)
            if retry_after.isdigit():
                delay = max(delay, int(retry_after))
            print(f"Retry offset {offset} after {delay}s ({error})", file=sys.stderr, flush=True)
            time.sleep(delay)


def collect(total, upstream, workers, first_size):
    spans = [(0, first_size)] + [(n, LIMIT) for n in range(first_size, total, LIMIT)]
    pages = {}
    print(f"Starting {len(spans)} pages; first page {first_size}", file=sys.stderr, flush=True)
    with ThreadPoolExecutor(max_workers=workers) as pool:
        jobs = {pool.submit(fetch, start, limit): (start, limit) for start, limit in spans}
        for job in as_completed(jobs):
            start, limit = jobs[job]
            count, revision, rows = job.result()
            if count != total or revision != upstream:
                raise ValueError(f"Revision/total changed at offset {start}: {count}, {revision}")
            if len(rows) != min(limit, total - start):
                raise ValueError(f"Short page at offset {start}: {len(rows)}")
            pages[start] = rows
            if len(pages) % 50 == 0:
                print(f"Read {len(pages)}/{len(spans)} pages", file=sys.stderr, flush=True)
    rows = [row for start, _ in spans for row in pages[start]]
    counts = Counter(row[0] for row in rows)
    duplicates = [problem for problem, n in counts.items() if n > 1]
    if len(rows) != total or len(counts) != total:
        raise ValueError(f"Expected {total} distinct roots; got {len(rows)} rows, {len(counts)} distinct, duplicates {duplicates[:15]}")
    return rows, len(spans)


def tsv_bytes(rows):
    output = io.StringIO(newline="")
    writer = csv.writer(output, delimiter="\t", lineterminator="\n")
    writer.writerow(COLUMNS)
    writer.writerows(rows)
    return output.getvalue().encode("utf-8")


def sha(data):
    return hashlib.sha256(data).hexdigest()


def publish(path, binary):
    temporary = path.with_name("." + path.name + f".{os.getpid()}.tmp")
    temporary.write_bytes(binary)
    temporary.replace(path)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--workers", type=int, default=6, choices=range(3, 7))
    parser.add_argument("--expected", type=int, default=None, help="Require this exact API total")
    parser.add_argument("--out", type=Path, default=Path(__file__).resolve().parent)
    args = parser.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    started = utc()
    total, upstream, probe = fetch(0, 1)
    if total < 1 or len(probe) != 1 or args.expected is not None and total != args.expected:
        raise ValueError(f"Unexpected initial API total {total}")
    first, pages = collect(total, upstream, args.workers, LIMIT)
    middle = utc()
    other, verification_pages = collect(total, upstream, args.workers, 103)
    first_ids = [r[0] for r in first]
    second_ids = [r[0] for r in other]
    if first_ids != second_ids:
        missing = sorted(set(first_ids) - set(second_ids))
        extra = sorted(set(second_ids) - set(first_ids))
        mismatches = sum(a != b for a, b in zip(first_ids, second_ids))
        raise ValueError(f"Roster moved between captures; {mismatches} positions differ, removed {missing[:12]}, added {extra[:12]}")
    differences = Counter()
    for before, after in zip(first, other):
        for index, name in enumerate(COLUMNS):
            if before[index] != after[index]:
                differences[name] += 1
    if any(COLUMNS[i] in differences for i in STATIC):
        raise ValueError(f"Static fields changed between captures: {dict(differences)}")
    data = tsv_bytes(other)
    output = io.BytesIO()
    with gzip.GzipFile(filename="", mode="wb", fileobj=output, compresslevel=9, mtime=0) as compressed:
        compressed.write(data)
    packed = output.getvalue()
    if gzip.decompress(packed) != data:
        raise ValueError("Compressed-data round trip failed")
    metadata = {
        "source": API, "query": {"sort": "prize", "limit": LIMIT, "pagination": "offset"},
        "ordered_by": "API sort=prize response order, ascending offset",
        "capture_started_utc": started, "verification_started_utc": middle, "completed_utc": utc(),
        "source_upstream": upstream, "workers": args.workers, "api_total": total,
        "root_rows": len(other), "unique_ids": len(set(second_ids)), "duplicate_rows": len(other) - len(set(second_ids)),
        "first_pass": {"pages": pages, "first_page_size": LIMIT},
        "second_pass": {"pages": verification_pages, "first_page_size": 103, "rest_page_size": LIMIT},
        "ordered_ids_identical": True, "static_projection_identical": True,
        "status_differences_between_passes": dict(differences), "status_source": "second pass",
        "columns": list(COLUMNS), "booleans": "true/false; empty cell when absent or null",
        "json_columns": ["prize_json", "fields_json"], "gzip_mtime": 0,
        "columns_checked_static": [COLUMNS[i] for i in STATIC],
        "first_id": first_ids[0], "last_id": first_ids[-1],
        "sample": [dict(zip(COLUMNS, other[i])) for i in sorted({0, 199, total//2, total-1}) if i < total],
        "raw_prize_nonnull": sum(r[2] != "null" for r in other),
        "source_millennium_prize": sum(r[7] == "Millennium Prize" for r in other),
        "missing_solved": sum(r[4] == "" for r in other), "missing_liveAgents": sum(r[5] == "" for r in other),
        "sha256_ordered_ids_newline_terminated": sha(("\n".join(second_ids)+"\n").encode("utf-8")),
        "sha256_tsv": sha(data), "tsv_bytes": len(data), "sha256_gzip": sha(packed), "gzip_bytes": len(packed),
    }
    publish(args.out / "roots.tsv.gz", packed)
    publish(args.out / "roots.metadata.json", (json.dumps(metadata, ensure_ascii=False, indent=2)+"\n").encode("utf-8"))
    print(json.dumps({k: metadata[k] for k in ("api_total", "unique_ids", "duplicate_rows", "gzip_bytes", "sha256_gzip", "first_id", "last_id", "status_differences_between_passes")}), flush=True)


if __name__ == "__main__":
    main()
