"""Read the official filing ledger and authenticate the five-endpoint proof archive."""
import argparse
import base64
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile
from time import sleep
from urllib.parse import urlencode
from urllib.request import Request, urlopen
from zipfile import ZipFile

HERE = Path(__file__).resolve().parent
OUT = Path("w844-original-receipts")
SITE = "https://lefttosolve.com"

def digest(data):
    return hashlib.sha256(data).hexdigest()

def write(name, value):
    OUT.mkdir(exist_ok=True)
    (OUT / name).write_text(json.dumps(value, indent=2) + "\n", encoding="utf-8")

def receive(url):
    request = Request(url, headers={"User-Agent": "math-work-proof-priority-audit/1.0", "Accept": "application/json"})
    for attempt in range(3):
        try:
            with urlopen(request, timeout=30) as response:
                raw = response.read()
                return {"url": url, "status": response.status, "observed": datetime.now(timezone.utc).isoformat(),
                        "sha256": digest(raw), "raw_b64": base64.b64encode(raw).decode(),
                        "body": json.loads(raw)}
        except (OSError, ValueError):
            if attempt == 2:
                raise
            sleep(2 ** attempt)

def site_priority():
    paths = json.loads((HERE / "official-current-paths.json").read_bytes())["paths"]
    views = []
    for offset in range(0, len(paths), 20):
        keys = ",".join(paths[offset:offset+20])
        param = {"view": "earliest", "paths": keys}
        views.append(SITE + "/api/queue?" + urlencode(param))
        for handle in ("tharunekam", "julianibarz"):
            views.append(SITE + "/api/pending?" + urlencode(dict(param, by=handle)))
    views.append(SITE + "/api/receipts?after=50487&limit=1")
    observations = []
    errors = {}
    with ThreadPoolExecutor(max_workers=3) as pool:
        requested = [(url, pool.submit(receive, url)) for url in views]
        for url, request in requested:
            try:
                observations.append(request.result())
            except (OSError, ValueError) as exc:
                errors[url] = str(exc)
    for row in observations:
        if "/api/queue?" in row["url"]:
            if row["body"].get("enabled") is not True or row["body"].get("live") is not True:
                raise ValueError("Signed service unavailable")
        if "/api/receipts?" not in row["url"] and not isinstance(row["body"].get("earliest"), dict):
            raise ValueError("Missing official priority view")
    record = {"paths": paths, "observations": observations, "errors": errors, "complete": not errors}
    write("signed-ordinary.json", record)
    print("W844_OFFICIAL_PRIORITY " + json.dumps(record, separators=(",", ":")), flush=True)
    if errors:
        raise RuntimeError("One or more public authority reads failed; inspect retained response records")

def original_archive():
    metadata = json.loads((HERE / "seven-rank-groups/verified-common-artifact.json").read_bytes())
    if metadata["workflow_run"]["id"] != 47767132433 or metadata["id"] != 16049843763:
        raise ValueError("Unexpected original archive")
    expected = "02ec9cbdfd87d551cfcd9fce3d6e6fc5d207bf87ca95f2cc772230c61f628c02"
    with tempfile.TemporaryDirectory() as folder:
        path = Path(folder) / "native.zip"
        with path.open("wb") as output:
            subprocess.run(["gh", "api", "repos/tharunekam/math-work/actions/artifacts/16049843763/zip"],
                           stdout=output, check=True)
        if path.stat().st_size != metadata["size_in_bytes"]:
            raise ValueError("Original compressed length changed")
        with path.open("rb") as inp:
            observed = hashlib.file_digest(inp, "sha256").hexdigest()
        if observed != expected or metadata["digest"] != "sha256:" + observed:
            raise ValueError("Original compressed SHA256 changed")
        receipts = {}
        with ZipFile(path) as archive:
            def read(suffix):
                hits = [n for n in archive.namelist() if n == suffix or n.endswith("/" + suffix)]
                if len(hits) != 1:
                    raise ValueError((suffix, hits))
                return archive.read(hits[0])
            for name in ("all-five/whole-kernel.json", "outer-82/W844AllResidualRanks.json",
                         "outer-82/provenance.json", "outer-82/complete-object-sha256.json",
                         "all-five/object-sha256.json"):
                data = read(name)
                receipts[name] = {"sha256": digest(data), "bytes": len(data), "body": json.loads(data),
                                  "raw_b64": base64.b64encode(data).decode()}
            inventory = receipts["all-five/object-sha256.json"]["body"]
            if inventory != receipts["outer-82/complete-object-sha256.json"]["body"]:
                raise ValueError("Original inventories disagree")
            whole = receipts["all-five/whole-kernel.json"]["body"]
            outer = receipts["outer-82/W844AllResidualRanks.json"]["body"]
            if whole["exit"] or outer["exit"]:
                raise ValueError("Original endpoint or residual verdict failed")
            names = ["W844AllEndpoints.olean", "W844AllResidualRanks.olean"]
            final = {n: digest(read("all-five/objects/" + n)) for n in names}
            if (final[names[0]] != whole["olean_sha256"] or outer["objects"] != {names[1]: final[names[1]]}
                    or any(final[n] != inventory[n] for n in names)):
                raise ValueError("Final declarations do not match original bytes")
    out = {"metadata": metadata, "measured_zip_sha256": observed, "final_olean_sha256": final,
           "original_receipts": receipts}
    write("original-native.json", out)
    print("W844_ORIGINAL_NATIVE " + json.dumps(out, separators=(",", ":")), flush=True)

if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("operation", choices=["signed", "archive"])
    args = parser.parse_args()
    if args.operation == "signed":
        site_priority()
    else:
        original_archive()
