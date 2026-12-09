"""Verify the public SHA-256 receipt chain and exact registered H1/H2 priority."""
import argparse
import datetime
import gzip
import hashlib
import json
from pathlib import Path
from urllib.parse import urlencode
from urllib.request import Request, urlopen

PARENT = "proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R2.H2.R2.H2.R1.H2.R1.H2.R1.H4.R1."
PATHS = {PARENT + "H1.lean", PARENT + "H2.lean"}


def fetch(service, params):
    url = "https://lefttosolve.com/api/" + service + "?" + urlencode(params)
    request = Request(url, headers={"User-Agent": "curl/8.11.0", "Accept": "application/json"})
    with urlopen(request, timeout=25) as response:
        return {"url": url, "http_status": response.status, "http_date": response.headers.get("Date"),
                "body": json.load(response)}


def verify(caches, pinned_seq=None):
    count = 0
    previous = "0" * 64
    matches = []
    def advance(row):
        nonlocal count, previous
        fields = row["line"].split(" ")
        digest = hashlib.sha256(row["line"].encode()).hexdigest()
        if row["seq"] != count + 1 or int(fields[1]) != count + 1 or fields[9] != previous or digest != row["entryHash"]:
            raise ValueError(f"Broken chain after sequence {count}")
        count, previous = count + 1, digest
        if fields[4] in PATHS:
            matches.append(row)
    for cache in caches:
        with gzip.open(cache, "rt", encoding="utf-8") as file:
            for line in file:
                if pinned_seq is not None and count == pinned_seq:
                    break
                advance(json.loads(line))
    page = fetch("receipts", {"after": count, "limit": 1000})["body"]
    head = page["head"]
    target = head["seq"] if pinned_seq is None else pinned_seq
    if not count <= target <= head["seq"]:
        raise ValueError("Requested head outside available chain")
    while count < target:
        before = count
        for row in page["receipts"]:
            if count == target: break
            advance(row)
        if count == before:
            raise ValueError("Empty or non-advancing receipt page")
        if count < target:
            page = fetch("receipts", {"after": count, "limit": 1000})["body"]
    if count == head["seq"] and previous != head["hash"]:
        raise ValueError("Service head digest differs")
    params = {"view": "earliest", "paths": ",".join(sorted(PATHS))}
    return {"observed_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
            "signed_chain_from_genesis": True, "verified_receipts": count, "head_hash": previous,
            "official_head_at_start": head, "checked_paths": sorted(PATHS), "signed_matches": matches,
            "signed_earliest": fetch("queue", params),
            "pending_earliest": fetch("pending", dict(params, by="fleet-audit-readonly"))}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cache", action="append", type=Path, default=[], help="Ordered gzipped NDJSON chain segments")
    parser.add_argument("--through", type=int, help="Stop at this fixed receipt number")
    args = parser.parse_args()
    print(json.dumps(verify(args.cache, args.through), indent=2))
