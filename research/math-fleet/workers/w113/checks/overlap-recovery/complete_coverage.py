"""Complete only the unresolved PR rows of a pinned source-tree census."""
import argparse
import concurrent.futures
import csv
import datetime
import hashlib
from html.parser import HTMLParser
import io
import json
import lzma
from pathlib import Path
import re
import subprocess
import tempfile
import time
import urllib.request
import zipfile

from audit_open_batch_trees import NEEDLES, contents, fetch_trees, git, tree

EXPECTED_ORIGINAL = "cfe83baef073d68db990524157af095436ae1caae2f1712c7e840edec8b239e1"
REPO = "lefttosolve2/open-math-agents"
SAFE_REPO = re.compile(r"[a-zA-Z0-9_.-]+/[a-zA-Z0-9_.-]+")
SHA = re.compile(r"[0-9a-f]{40}")


def write(path, value):
    temp = path.with_suffix(".writing")
    temp.write_text(json.dumps(value, sort_keys=True, separators=(",", ":")) + "\n")
    temp.replace(path)


class PullRequestPage(HTMLParser):
    def __init__(self):
        super().__init__()
        self.rows = []

    def handle_data(self, text):
        if '"headSha"' not in text:
            return
        try:
            self.rows.append(json.loads(text)["payload"]["pullRequestsLayoutRoute"]["pullRequest"])
        except (ValueError, TypeError, KeyError):
            pass


def metadata(n):
    url = f"https://github.com/{REPO}/pull/{n}"
    for retry in range(4):
        try:
            request = urllib.request.Request(url, headers={"User-Agent": "W113-mathematical-source-audit"})
            with urllib.request.urlopen(request, timeout=30) as response:
                if response.url != url:
                    raise ValueError("unexpected PR page redirection")
                page = PullRequestPage()
                page.feed(response.read().decode())
            row, = page.rows
            repository = row["headRepositoryOwnerLogin"] + "/" + row["headRepositoryName"]
            if row["number"] != n or not SAFE_REPO.fullmatch(repository) or not SHA.fullmatch(row["headSha"]):
                raise ValueError("unexpected PR row")
            return {"pr": n, "head": row["headSha"], "repository": repository,
                    "ref": row["headBranch"], "state": row["state"], "metadata_url": url,
                    "metadata_checked_utc": datetime.datetime.now(datetime.timezone.utc).isoformat()}
        except (OSError, ValueError, TypeError, KeyError):
            if retry == 3:
                raise
            time.sleep(2 ** retry)


def verified_objects(repo, keys):
    for oid, kind, data in contents(repo, keys):
        header=kind+b" "+str(len(data)).encode()+b"\0"
        if hashlib.sha1(header+data).hexdigest()!=oid:
            raise ValueError("Git object differs from its advertised ID")
        yield oid, kind, data


def inspect_group(repository, rows, cache, scratch):
    if not SAFE_REPO.fullmatch(repository) or not all(SHA.fullmatch(row["head"]) for row in rows):
        raise ValueError("invalid immutable Git request")
    with tempfile.TemporaryDirectory(dir=scratch) as tmp:
        repo = Path(tmp)
        git(repo, "init", "--bare", "--quiet")
        git(repo, "remote", "add", "fork", "https://github.com/" + repository + ".git")
        heads = {row["head"] for row in rows}
        git(repo, "fetch", "--quiet", "--no-tags", "--no-write-fetch-head", "--depth=1",
            "--filter=tree:0", "fork", *sorted(heads))
        roots = {}
        for h, kind, data in verified_objects(repo, heads):
            if kind != b"commit" or not data.startswith(b"tree "):
                raise ValueError("unexpected Git commit")
            roots[h] = data.splitlines()[0][5:].decode()
        fetch_trees(repo, "fork", roots.values())
        dirs = {}
        for h, kind, data in verified_objects(repo, roots.values()):
            if kind != b"tree":
                raise ValueError("unexpected Git root")
            dirs[h] = {p.decode(): o for p, o in tree(data) if p in (b"reductions", b"proofs")}
        needed = {v for d in dirs.values() for v in d.values()}
        hits = {v: cache[v] for v in needed if v in cache}
        fresh = needed - hits.keys()
        fetch_trees(repo, "fork", fresh)
        for h, kind, data in verified_objects(repo, fresh):
            if kind != b"tree":
                raise ValueError("unexpected source directory")
            hits[h] = {p.decode(): oid for p, oid in tree(data) if any(p.startswith(n) for n in NEEDLES)}
        return [{**r, "transport_repository": repository, "tree": roots[r["head"]], "dirs": dirs[roots[r["head"]]],
                 "matches": {d + "/" + p: oid for d, h in dirs[roots[r["head"]]].items()
                             for p, oid in hits[h].items()}} for r in rows]


def merge_cache(cache, rows):
    for row in rows:
        for d, h in row["dirs"].items():
            hits = {p.split("/", 1)[1]:oid for p, oid in row["matches"].items() if p.startswith(d+"/")}
            if h in cache and cache[h] != hits:
                raise ValueError("inconsistent content for a directory tree")
            cache[h] = hits


def main(previous, census_file, output, seeds, available_only, upstream_first):
    output.mkdir(exist_ok=True, parents=True)
    if hashlib.sha256(previous.read_bytes()).hexdigest() != EXPECTED_ORIGINAL:
        raise ValueError("incorrect original artifact")
    with zipfile.ZipFile(previous) as archive:
        status = json.loads(archive.read("coverage.json"))
        packed = archive.read("scanned-heads.jsonl.xz")
    if hashlib.sha256(packed).hexdigest() != status["compressed_head_ledger_sha256"]:
        raise ValueError("invalid predecessor ledger")
    unpacked = lzma.decompress(packed)
    if hashlib.sha256(unpacked).hexdigest() != status["head_ledger_sha256"]:
        raise ValueError("invalid uncompressed predecessor")
    rows = [json.loads(line) for line in unpacked.splitlines()]
    done = {r["pr"]: r for r in rows}
    b = census_file.read_bytes()
    if hashlib.sha256(b).hexdigest() != status["census_sha256"]:
        raise ValueError("wrong registered census")
    numbers = {int(r["pr"]) for r in csv.DictReader(io.StringIO(b.decode()), delimiter="\t")}
    if not done.keys() <= numbers or len(rows) != len(done):
        raise ValueError("invalid predecessor rows")
    missing = numbers - done.keys()
    assert len(missing) == status["not_yet_inspected"]
    ledger_file = output / "recovered.json"
    recovered = json.loads(ledger_file.read_bytes()) if ledger_file.exists() else {}
    cache = {}
    merge_cache(cache, [*rows, *recovered.values()])
    meta_file = output / "metadata.json"
    initial = json.loads(seeds.read_bytes()) if seeds else {}
    if meta_file.exists():
        initial.update(json.loads(meta_file.read_bytes()))
    meta = {str(n): initial[str(n)] for n in missing if str(n) in initial}
    remaining = [] if available_only else sorted(missing - {int(n) for n in meta})
    with concurrent.futures.ThreadPoolExecutor(5) as pool:
        threads = {pool.submit(metadata, n): n for n in remaining}
        for task in concurrent.futures.as_completed(threads):
            n = threads[task]
            try:
                meta[str(n)] = task.result()
                write(meta_file, meta)
            except Exception as exc:
                print("PR metadata unavailable", n, str(exc), flush=True)
    print("immutable PR metadata", len(meta), "of", len(missing), flush=True)
    groups = {}
    for n in sorted(missing - {int(n) for n in recovered}):
        record = meta.get(str(n), {})
        if record.get("repository"):
            groups.setdefault(record["repository"], []).append(record)
    queue = [(k, v[i:i+16]) for k,v in groups.items() for i in range(0,len(v),16)]
    if upstream_first:
        known=[r for rows in groups.values() for r in rows]
        queue=[(REPO, known[i:i+32]) for i in range(0,len(known),32)]
    failures = []
    with concurrent.futures.ThreadPoolExecutor(2) as pool:
        active = {}
        while queue or active:
            while queue and len(active) < 2:
                fork, group = queue.pop(0)
                task = pool.submit(inspect_group, fork, group, dict(cache), output)
                active[task] = (fork, group)
            for task in concurrent.futures.wait(active, return_when=concurrent.futures.FIRST_COMPLETED).done:
                fork, group = active.pop(task)
                try:
                    attached = task.result()
                except (OSError, ValueError, subprocess.SubprocessError) as exc:
                    if len(group)>1:
                        half=len(group)//2
                        queue.extend([(fork,group[:half]),(fork,group[half:])])
                    elif upstream_first and fork==REPO and group[0]["repository"]!=REPO:
                        queue.append((group[0]["repository"],group))
                    else:
                        failures.append([group[0]["pr"],str(exc)])
                    continue
                merge_cache(cache, attached)
                recovered.update({str(r["pr"]):r for r in attached})
                write(ledger_file, recovered)
                print("resolved", len(recovered), "of", len(missing), flush=True)
    if {int(n) for n in recovered} - missing:
        raise ValueError("nonexclusive recovery")
    ordered = sorted([*rows,*recovered.values()], key=lambda r:r["pr"])
    encoded = b"".join((json.dumps(row,sort_keys=True,separators=(",",":"))+"\n").encode() for row in ordered)
    packed = lzma.compress(encoded, preset=6)
    (output/"complete-heads.jsonl.xz").write_bytes(packed)
    summary = {**status, "previous_artifact":15934813287, "previous_artifact_sha256":EXPECTED_ORIGINAL,
               "additional_immutable_heads":len(recovered), "actual_contributor_fork_head_trees":
               status["actual_contributor_fork_head_trees"]+len(recovered),"total_verified_PR_heads":len(ordered),
               "distinct_source_directory_trees":len(cache),"not_yet_inspected":len(numbers)-len(ordered),
               "whole_snapshot_inspected":len(numbers)==len(ordered),
               "matching_prs":{str(r["pr"]):r["matches"] for r in ordered if r["matches"]},
               "compressed_head_ledger_sha256":hashlib.sha256(packed).hexdigest(),
               "head_ledger_sha256":hashlib.sha256(encoded).hexdigest(),
               "unrecovered_ids":sorted(missing-{int(n) for n in recovered}),"failed_fetches":failures}
    write(output/"complete-coverage.json",summary)
    print(json.dumps({k:v for k,v in summary.items() if k not in ("failed_fetches","unrecovered_ids")}),flush=True)
    if not summary["whole_snapshot_inspected"]:
        raise SystemExit(1)


if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    for arg in ("previous","census","output"):
        parser.add_argument(arg,type=Path)
    parser.add_argument("--seeds",type=Path)
    parser.add_argument("--upstream-first",action="store_true",help="Fetch contributor commit IDs through the upstream fork network in batches.")
    parser.add_argument("--available-only",action="store_true",help="Inspect already authenticated metadata and leave unknown heads explicit.")
    args=parser.parse_args()
    main(args.previous,args.census,args.output,args.seeds,args.available_only,args.upstream_first)
