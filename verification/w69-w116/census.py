"""Read-only W116 path census using the exact repository publisher."""
import datetime as dt
import gzip
import hashlib
import json
from pathlib import Path
import sys
import time

sys.path.insert(0, str(Path("tools").resolve()))
import oma_publish as publisher

directory = Path("preflight-output")
directory.mkdir(exist_ok=True)
targets = json.loads(Path("verification/w69-w116/inputs.json").read_text())
excluded = set(targets["exclusion_paths"])
cache = {}
inventories = []
stock_list = publisher.open_competing_batches


def record_listing(*args, **kwargs):
    listing = stock_list(*args, **kwargs)
    inventories.append(listing)
    print(f"{publisher.timestamp()} listed {len(listing)} open batch PRs", flush=True)
    return listing


publisher.open_competing_batches = record_listing
state = {"competing_batch_files": cache}
started = publisher.timestamp()


def checkpoint():
    raw = json.dumps(cache, separators=(",", ":"), sort_keys=True).encode()
    (directory / "batch-file-cache.json.gz").write_bytes(gzip.compress(raw, mtime=0))


def current_ref(repo, branch):
    return publisher.gh_json(f"repos/{repo}/git/ref/heads/{branch}")["object"]["sha"]


def scan():
    paths = publisher.competing_batch_paths(state)
    listing = inventories[-1]
    matches = {str(n): sorted(excluded.intersection(cache[str(n)]["paths"]))
               for n in listing if excluded.intersection(cache[str(n)]["paths"])}
    if any(cache[str(n)]["identity"] != publisher.batch_identity(pr)
           for n, pr in listing.items()):
        raise RuntimeError("census identity mismatch")
    return paths, listing, matches


deadline = time.monotonic() + 72 * 60
try:
    while True:
        try:
            paths, listed, matches = scan()
            # Re-list independently after the expensive file collection. The second
            # call reuses only paths whose complete stock identities still match.
            paths, listed, matches = scan()
            fork_sha = current_ref(targets["fork"], targets["fork_branch"])
            if fork_sha != targets["fork_head"]:
                raise RuntimeError("clean fork head changed")
            ids = {str(n): publisher.batch_identity(pr) for n, pr in listed.items()}
            summary = {"started_at": started, "finished_at": publisher.timestamp(),
                       "fork_head": fork_sha, "main": current_ref(publisher.UPSTREAM, "main"),
                       "open_batch_prs": len(listed), "distinct_source_paths": len(paths),
                       "excluded_paths": sorted(excluded), "overlaps": matches,
                       "inventory_sha256": hashlib.sha256(json.dumps(ids, sort_keys=True).encode()).hexdigest(),
                       "complete": True}
            (directory / "summary.json").write_text(json.dumps(summary, indent=2) + "\n")
            print("W116_PREFLIGHT " + json.dumps(summary), flush=True)
            break
        except publisher.Unavailable as error:
            checkpoint()
            print(f"{publisher.timestamp()} retry after {error}; {len(cache)} file maps retained", flush=True)
            if time.monotonic() + 120 >= deadline:
                raise
            time.sleep(75)
finally:
    checkpoint()
