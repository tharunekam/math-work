"""Read original upstream checker dispositions for the exact 18 open PR heads."""
import hashlib
import io
import json
import os
from pathlib import Path
import re
import subprocess
import zipfile

ROOT = Path(__file__).parent
inputs = json.loads((ROOT / "ordinary-open-heads.json").read_text())
repo = inputs["upstream"]
rows = {str(r["pr"]): dict(r, evidence=[]) for r in inputs["requests"]}
by_head = {r["head"]: str(r["pr"]) for r in inputs["requests"]}


def gh(endpoint, raw=False):
    command = ["gh", "api"]
    if raw:
        command.extend(["-H", "Accept: application/vnd.github.raw+json"])
    command.append(f"repos/{repo}/{endpoint}")
    return subprocess.check_output(command)


def add(pr, source, filename, line):
    rows[pr]["evidence"].append({"archive": source, "file": filename, "record": line})


def collect(source, filename, data):
    for line in data.decode("utf-8").splitlines():
        if not line:
            continue
        if filename == "verdicts.jsonl":
            d = json.loads(line)
            pr = str(d.get("pr", ""))
            if pr in rows and rows[pr]["head"] in line:
                add(pr, source, filename, d)
        else:
            tokens = line.split()
            matching = {by_head[t] for t in tokens if t in by_head}
            for pr in matching:
                add(pr, source, filename, line)


def main():
    names = {"done.tsv", "rej.tsv", "rej-partial.tsv", "reviewed.tsv",
             "recheck.tsv", "verdicts.jsonl", "routes.tsv", "discovery.tsv",
             "heads.tsv", "head-routes.tsv", "open.txt"}
    markers = gh(f"contents/done.list?ref={inputs['merger_commit']}", raw=True)
    blob = hashlib.sha1(f"blob {len(markers)}\0".encode() + markers).hexdigest()
    if blob != inputs["merger_done_blob"]:
        raise ValueError("original merger checkpoint changed")
    done = set(markers.splitlines())
    for pr, r in rows.items():
        r["disposed_at_checkpoint"] = f"pr.{pr}.{r['head']}".encode() in done
    for archive in inputs["archives"]:
        data = gh(f"actions/artifacts/{archive['id']}/zip")
        digest = "sha256:" + hashlib.sha256(data).hexdigest()
        if digest != archive["digest"]:
            raise ValueError(f"upstream artifact digest mismatch {archive['name']}")
        with zipfile.ZipFile(io.BytesIO(data)) as z:
            for member in z.namelist():
                filename = member.rsplit("/", 1)[-1]
                if filename in names:
                    collect(archive["name"], filename, z.read(member))
        print("read", archive["name"], archive["id"], flush=True)
    result = {"batch_run": inputs["batch_run"], "merger_commit": inputs["merger_commit"],
              "canonical_main": inputs["canonical_main"], "requests": list(rows.values())}
    out = Path("results")
    out.mkdir(exist_ok=True)
    (out / "ordinary.json").write_text(json.dumps(result, indent=2) + "\n")
    for pr, row in rows.items():
        hits = [r for r in row["evidence"] if r["file"] == "verdicts.jsonl"]
        print("ORDINARY", pr, row["disposed_at_checkpoint"], *[r["record"] for r in hits])
    print("SHA256", hashlib.sha256((out / "ordinary.json").read_bytes()).hexdigest())


if __name__ == "__main__":
    main()
