"""Read and verify the public receipts for the exact E138 paths, without writing to the site."""
import datetime
import hashlib
import json
import pathlib
import urllib.request

UTC = datetime.timezone.utc
ENDPOINT = "https://lefttosolve.com/api/receipts"
PREFIX = "Erdos138.erdos_138.variants.upper.R2.H2.R1"
PATHS = {
    "reductions/" + PREFIX + ".lean": "8b86cfaada4250575c18bb502921ed79ab307858",
    "proofs/" + PREFIX + ".H1.lean": "50910431442fa47c2521a290a18c60cf9b357f02",
    "proofs/" + PREFIX + ".H3.lean": "688b5a04ca3f326c258c66fd3fe7814b554d219e",
    "proofs/" + PREFIX + ".H4.lean": "3e532310b69a428921f6edeb9e2ce1abd1f505e2",
}
CUTOFF = "2026-12-06T00:00:00"
MAX_PAGES = 48


def get(after, limit):
    req = urllib.request.Request(
        f"{ENDPOINT}?after={after}&limit={limit}",
        headers={"User-Agent": "E138-math-work-public-receipt-reader/1.0", "Accept": "application/json"},
    )
    with urllib.request.urlopen(req, timeout=15) as response:
        return json.load(response)


def item(row):
    content = row["line"]
    parts = content.split(" ")
    if len(parts) != 10 or parts[0] != "r1" or int(parts[1]) != row["seq"]:
        raise ValueError("invalid canonical receipt")
    digest = hashlib.sha256(content.encode("utf-8")).hexdigest()
    if digest != row["entryHash"]:
        raise ValueError("invalid canonical receipt SHA256")
    return parts, digest


def scan(result):
    first = get(0, 1)
    head = first["head"]
    stop = int(head["seq"])
    result.update(head=head, cutoff_utc=CUTOFF+"Z")
    if stop == 0:
        result["complete"] = True
        return
    lo, hi = 1, stop + 1
    if stop > MAX_PAGES * 1000:
        while lo < hi:
            mid = (lo + hi) // 2
            parts, _ = item(get(mid - 1, 1)["receipts"][0])
            if parts[2][:19] < CUTOFF:
                lo = mid + 1
            else:
                hi = mid
    start = lo
    if stop - start + 1 > MAX_PAGES * 1000:
        start = stop - MAX_PAGES * 1000 + 1
        result["limited"] = True
    cursor = start - 1
    previous = "0"*64 if cursor == 0 else item(get(cursor - 1, 1)["receipts"][0])[1]
    result.update(first_seq=start, last_verified_seq=cursor, last_verified_hash=previous)
    while cursor < stop:
        rows = get(cursor, min(1000, stop-cursor))["receipts"]
        if not rows:
            raise ValueError("page ended before snapshot head")
        for row in rows:
            parts, digest = item(row)
            if row["seq"] != cursor + 1 or parts[9] != previous:
                raise ValueError("disconnected chain")
            cursor = row["seq"]
            previous = digest
            if cursor == start:
                result["first_utc"] = parts[2]
            if parts[4] in PATHS:
                result["matches"].append({
                    "seq":cursor, "received":parts[2], "handle":parts[3], "path":parts[4],
                    "blob":parts[5], "sha256":parts[6], "submission":parts[7],
                    "matches_repaired_fork":parts[5]==PATHS[parts[4]],
                })
        result.update(last_verified_seq=cursor, last_verified_hash=previous)
    if head.get("hash") != previous:
        raise ValueError("snapshot head hash mismatch")
    result["complete"] = not result.get("limited", False)


result = {"endpoint": ENDPOINT, "started": datetime.datetime.now(UTC).isoformat(),
          "matches": [], "expected_paths":PATHS, "complete":False}
try:
    scan(result)
except Exception as exc:
    result["read_error"] = f"{type(exc).__name__}: {exc}"
result["finished"] = datetime.datetime.now(UTC).isoformat()
out = pathlib.Path("results/public-site-receipt-chain.json")
out.parent.mkdir(exist_ok=True)
out.write_text(json.dumps(result, indent=2)+"\n", encoding="utf-8")
print(json.dumps(result, separators=(",",":")))
