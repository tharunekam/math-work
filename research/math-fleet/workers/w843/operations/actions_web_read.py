"""Preserve public Actions summaries, original artifact digests and read errors."""

from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone
from hashlib import sha256
from html import unescape
from pathlib import Path
from urllib.request import Request, urlopen
import gzip
import json
import re
import sys


ROOT = Path(__file__).resolve().parent


def summary_from_html(raw):
    page = raw.decode()
    labels = re.findall(
        r'aria-label="((?:failed|failure|successful|success|in progress|'
        r'currently running|queued|cancelled|skipped): [^"]*)"',
        page,
        re.IGNORECASE,
    )
    status = re.search(r'>Status</span>\s*<span[^>]*>([^<]+)</span>', page)
    artifacts = dict(re.findall(
        r'id="artifact-(\d+)-hash"[^>]*>sha256:([0-9a-f]{64})', page
    ))
    return {
        "status_text": unescape(status.group(1)).strip() if status else None,
        "status_labels": sorted(set(labels)),
        "artifact_ids_sha256": artifacts,
    }


def record(run_id):
    url = f"https://github.com/tharunekam/math-work/actions/runs/{run_id}"
    request = Request(url, headers={"User-Agent": "math-fleet W843 verification"})
    with urlopen(request, timeout=25) as reply:
        raw = reply.read()
    observed = datetime.now(timezone.utc)
    filename = f"{run_id}-{observed.strftime('%Y%m%dT%H%M%S')}.html.gz"
    archive = ROOT / "public-actions" / filename
    archive.parent.mkdir(exist_ok=True)
    archive.write_bytes(gzip.compress(raw, mtime=0))
    return {
        "id": run_id,
        "url": url,
        "time": observed.isoformat(),
        "html_sha256": sha256(raw).hexdigest(),
        "html_archive": str(archive),
        **summary_from_html(raw),
    }


def collect(run_id):
    try:
        return record(run_id)
    except Exception as error:
        return {
            "id": run_id,
            "url": f"https://github.com/tharunekam/math-work/actions/runs/{run_id}",
            "time": datetime.now(timezone.utc).isoformat(),
            "status_text": None,
            "status_labels": [],
            "artifact_ids_sha256": {},
            "read_error": str(error),
            "error_type": type(error).__name__,
        }


if __name__ == "__main__":
    run_ids = list(map(int, sys.argv[1:]))
    with ThreadPoolExecutor(max_workers=3) as pool:
        rows = list(pool.map(collect, run_ids))
    timestamp = datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%S")
    receipt = ROOT / f"public-workflows-{timestamp}.json"
    receipt.write_text(json.dumps(rows, indent=2) + "\n")
    for row in rows:
        print(json.dumps({
            key: row.get(key)
            for key in ["id", "status_text", "artifact_ids_sha256", "read_error"]
        }))
    print(receipt)
