#!/usr/bin/env python3
"""Append and verify the five upstream batch path tables using an authenticated gh CLI."""

import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

PACKET = json.loads(Path(__file__).with_name("updates.json").read_text())
REPO = PACKET["repository"]
BATCH_PATH = re.compile(r"\| `((?:proofs|reductions|statements)/[A-Za-z0-9_.'-]+\.lean)` \|")


def api(path, *, data=None, pages=False):
    args = ["gh", "api", f"repos/{REPO}/{path}"]
    if pages:
        args.extend(["--paginate", "--slurp"])
    if data is not None:
        args.extend(["--method", "PATCH", "--input", "-"])
    proc = subprocess.run(
        args, input=json.dumps(data) if data is not None else None,
        stdout=subprocess.PIPE, text=True, check=True,
    )
    return json.loads(proc.stdout)


def apply(item):
    pr = item["number"]
    resource = f"pulls/{pr}"
    current = api(resource)
    if current["state"] != "open":
        return {"pr": pr, "status": "closed", "merged": current["merged"]}
    expected = (PACKET["author"], REPO, PACKET["base"], item["head"])
    actual = (current["user"]["login"], current["base"]["repo"]["full_name"],
              current["base"]["ref"], current["head"]["sha"])
    if actual != expected or not current["title"].lstrip().lower().startswith("[batch]"):
        raise ValueError(f"PR {pr}: head, owner, title, or base changed")
    files = [f for page in api(resource + "/files?per_page=100", pages=True) for f in page]
    if len(files) != current["changed_files"] or any(f["status"] != "added" for f in files):
        raise ValueError(f"PR {pr}: unexpected patch shape")
    paths = sorted(f["filename"] for f in files)
    if paths != sorted(item["paths"]):
        raise ValueError(f"PR {pr}: changed paths have moved")
    body = current["body"] or ""
    listed = sorted(set(BATCH_PATH.findall(body)))
    if listed == paths:
        return {"pr": pr, "head": item["head"], "status": "already listed", "paths": paths}
    if listed or hashlib.sha256(body.encode()).hexdigest() != item["body_sha256"]:
        raise ValueError(f"PR {pr}: author updated the description; inspect the new version")
    proposed = body + item["append"]
    if sorted(set(BATCH_PATH.findall(proposed))) != paths:
        raise ValueError(f"PR {pr}: prepared table disagrees with changed files")
    fresh = api(resource)
    if (fresh["state"] != "open" or fresh["head"]["sha"] != item["head"]
            or (fresh["body"] or "") != body):
        raise ValueError(f"PR {pr}: state, head, or description changed while reading")
    api(resource, data={"body": proposed})
    final = api(resource)
    if final["head"]["sha"] != item["head"] or final["body"] != proposed:
        raise ValueError(f"PR {pr}: body or head readback differed; inspect its current value")
    return {"pr": pr, "head": item["head"], "status": "verified", "paths": paths,
            "body_sha256": hashlib.sha256(proposed.encode()).hexdigest()}


def main():
    failures = 0
    for item in PACKET["entries"]:
        try:
            receipt = apply(item)
        except (OSError, ValueError, KeyError, subprocess.CalledProcessError) as error:
            failures += 1
            receipt = {"pr": item["number"], "status": "failed", "error": str(error)}
        print(json.dumps(receipt, ensure_ascii=False), flush=True)
    return int(failures != 0)


if __name__ == "__main__":
    sys.exit(main())
