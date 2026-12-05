"""Read W116's approved release and check filing priority without publishing."""
from contextlib import contextmanager
from datetime import datetime, timezone
from pathlib import Path
from urllib.parse import urlencode
import base64
import gzip
import importlib.util
import json
import os
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT / "w116-audit-results"
OUT.mkdir(exist_ok=True)
spec = importlib.util.spec_from_file_location("oma", ROOT / "tools/oma_publish.py")
oma = importlib.util.module_from_spec(spec)
spec.loader.exec_module(oma)
WORK = "tharunekam/math-work"
UP = "lefttosolve2/open-math-agents"
UP_GIT = "https://github.com/" + UP + ".git"
FORK_GIT = "https://github.com/tharunekam/open-math-agents.git"
EXPECTED = "37d2b9048521ac00ac77a6b6ef202e8cb89cb3e8"
RELEASE_FILE = "verification/oma-publication/verified-fork.json"
OPS = "research/agent-operations/CONTROL.json"


def utc(seconds=None):
    return datetime.fromtimestamp(seconds or time.time(), timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def run(*args, stdin=None, timeout=240):
    return subprocess.check_output(args, input=stdin, timeout=timeout)


def api(endpoint):
    return json.loads(run("gh", "api", "--method", "GET", endpoint, timeout=60))


def repo_json(ref, path):
    item = api(f"repos/{WORK}/contents/{path}?{urlencode({'ref': ref})}")
    return json.loads(base64.b64decode(item["content"]))


def save(name, value):
    (OUT / name).write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")


def live_snapshot(packet):
    branch = packet["fork_branch"]
    query = urlencode({"state": "all", "base": "main", "head": "tharunekam:" + branch})
    prs = api(f"repos/{UP}/pulls?{query}")
    exclusions = set(packet["exclusion_paths"])
    fork = run("git", "ls-remote", "--refs", FORK_GIT, "refs/heads/" + branch).decode().split()[0]
    git("fetch", "--quiet", "--no-tags", "--depth=1", "--filter=blob:none", UP_GIT,
        "+refs/heads/main:refs/audit/main")
    head = git("rev-parse", "refs/audit/main").decode().strip()
    result = git("ls-tree", "-r", "-z", head, "--", *sorted(exclusions | set(packet["prerequisites"])))
    files = {}
    for row in result.rstrip(b"\0").split(b"\0"):
        if row:
            meta, path = row.split(b"\t", 1)
            files[path.decode()] = meta.split()[2].decode()
    release = repo_json("main", RELEASE_FILE)
    original = repo_json(release["claim_commit"], OPS)["tasks"][release["task"]]
    current = repo_json("agent-operations", OPS)["tasks"].get(release["task"], {})
    return {
        "time": utc(), "canonical": head, "fork": fork, "exact_fork": fork == EXPECTED,
        "owner": current, "owner_unchanged": current == original and current["phase"] == "ready",
        "own_prs": [{"url": r["html_url"], "state": r["state"], "head": r["head"]["sha"]} for r in prs],
        "canonical_overlaps": {p: files[p] for p in sorted(exclusions & files.keys())},
        "prerequisite_changes": {p: files.get(p) for p, oid in packet["prerequisite_blobs"].items()
                                 if files.get(p) != oid},
        "pending_prs": oma.earlier_paths(exclusions, include_owner=True),
        "signed_paths": sorted(oma.site_earliest(exclusions)),
        "release_fork": release["head"], "checker_receipt": packet["clean_receipt"],
    }


def git(*args, stdin=None, timeout=240):
    return run("git", "--git-dir=" + str(OUT / "upstream.git"), "-c", "pack.threads=1",
               "-c", "fetch.negotiationAlgorithm=noop", *args, stdin=stdin, timeout=timeout)


def listed_prs(updated=None):
    """Use the normal publisher census, falling back to bounded REST search windows."""
    try:
        return set(oma.open_competing_batches(updated_since=updated or "1970-01-01T00:00:00Z"))
    except (oma.Unavailable, KeyError, ValueError):
        pass
    listed = set()
    windows = [(0, int(time.time()))]
    while windows:
        start, end = windows.pop()
        # Timestamp zero must mean 1970 in the creation bound.
        begin = datetime.fromtimestamp(start, timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
        query = f'repo:{UP} is:pr is:open base:main in:title "[batch]" created:{begin}..{utc(end)}'
        if updated:
            query += " updated:>=" + updated
        args = {"q": query, "per_page": 100, "sort": "created", "order": "asc"}
        first = api("search/issues?" + urlencode(args))
        if first["incomplete_results"]:
            raise ValueError("Incomplete REST search window")
        if first["total_count"] > 1000:
            if start == end:
                raise ValueError("Overfull single-second census")
            mid = (start + end) // 2
            windows.extend([(start, mid), (mid + 1, end)])
            continue
        count = first["total_count"]
        rows = list(first["items"])
        for page in range(2, (count + 99) // 100 + 1):
            more = api("search/issues?" + urlencode(args | {"page": page}))
            if more["incomplete_results"]:
                raise ValueError("Incomplete REST search page")
            rows.extend(more["items"])
        if len(rows) != count:
            raise ValueError("REST search changed during pagination")
        listed.update(r["number"] for r in rows if r["title"].lower().startswith("[batch]"))
    return listed


@contextmanager
def objects():
    process = subprocess.Popen(["git", "--no-lazy-fetch", "--git-dir=" + str(OUT / "upstream.git"),
        "-c", "core.deltaBaseCacheLimit=32m", "cat-file", "--batch"], stdin=subprocess.PIPE,
        stdout=subprocess.PIPE)
    def read(oid, kind):
        process.stdin.write(oid.encode() + b"\n")
        process.stdin.flush()
        line = process.stdout.readline().split()
        if len(line) != 3 or line[:2] != [oid.encode(), kind]:
            raise ValueError(("unexpected object", oid, kind, line))
        size = int(line[2])
        value = process.stdout.read(size)
        if len(value) != size or process.stdout.read(1) != b"\n":
            raise ValueError(("short object", oid))
        return value
    try:
        yield read
    finally:
        process.stdin.close()
        process.stdout.close()
        if process.wait():
            raise ValueError("git cat-file failed")


def tree_entries(data):
    off = 0
    while off < len(data):
        end = data.index(b"\0", off)
        name = data[data.index(b" ", off, end) + 1:end]
        oid = data[end + 1:end + 21]
        if len(oid) != 20:
            raise ValueError("truncated Git tree entry")
        yield name, oid.hex()
        off = end + 21


def native(exclusions):
    wanted = {group.encode(): {p.split("/", 1)[1].encode(): p for p in exclusions
                               if p.startswith(group + "/")} for group in ("proofs", "reductions")}
    consulted = {}
    unused = []
    numbers = listed_prs()
    trees = {}
    for pass_number in range(2):
        since = utc(time.time() - 120)
        if pass_number:
            numbers |= listed_prs(updated=previous)
        previous = since
        remote = git("ls-remote", "--refs", UP_GIT, "refs/pull/*/head", timeout=300)
        refs = {int(ref.split("/")[2]): oid for row in remote.decode().splitlines()
                for oid, ref in [row.split()] if int(ref.split("/")[2]) in numbers}
        unused = sorted(numbers - refs.keys())
        unseen = {oid: n for n, oid in refs.items() if oid not in consulted}
        heads = list(unseen)
        print("census", len(numbers), "advertised", len(refs), "new heads", len(heads), flush=True)
        for off in range(0, len(heads), 100):
            group = heads[off:off + 100]
            # Fetch the object actually advertised. A pull ref can advance or be
            # force-updated during a 5,000-head sweep.
            fetch = "".join(f"+{h}:refs/audit/oid/{h}\n" for h in group)
            git("fetch", "--quiet", "--no-tags", "--no-write-fetch-head", "--filter=blob:none",
                "--depth=1", "--stdin", UP_GIT, stdin=fetch.encode(), timeout=330)
            with objects() as read:
                for h in group:
                    root = read(h, b"commit").split(b"\n", 1)[0]
                    if not root.startswith(b"tree "):
                        raise ValueError("unexpected commit tree")
                    found = {}
                    for dirname, oid in tree_entries(read(root[5:].decode(), b"tree")):
                        if dirname not in wanted:
                            continue
                        key = (dirname, oid)
                        if key not in trees:
                            targets = wanted[dirname]
                            trees[key] = {targets[n]: sha for n, sha in tree_entries(read(oid, b"tree"))
                                          if n in targets}
                        found.update(trees[key])
                    consulted[h] = found
            with (OUT / "checked-heads.jsonl").open("a") as f:
                for h in group:
                    print(json.dumps({"head": h, "matches": consulted[h]}), file=f)
            print("checked", len(consulted), flush=True)
    return {"census": len(numbers), "advertised": len(refs), "checked_head_count": len(consulted),
            "unadvertised_nohead": unused,
            "overlaps": {n: consulted[h] for n, h in refs.items() if consulted[h]}}


def main():
    mode = sys.argv[1]
    run("git", "init", "--bare", "--quiet", str(OUT / "upstream.git"))
    release = repo_json("main", RELEASE_FILE)
    rev, path = oma.receipt_location(release["packet"])
    packet = repo_json(rev, path)
    assert packet["fork_head"] == release["head"] == EXPECTED
    assert packet["upstream_base"] == release["base"] and len(packet["files"]) == 5
    assert len(packet["exclusion_paths"]) == 13 and len(packet["prerequisites"]) == 7
    paths = set(packet["exclusion_paths"])
    save("before.json", live_snapshot(packet))
    if mode == "publisher":
        state = {}
        try:
            oma.competing_batch_paths(state)
            all_paths = oma.competing_batch_paths(state)
        finally:
            with gzip.open(OUT / "publisher-changed-files.json.gz", "wt") as stream:
                json.dump(state, stream, separators=(",", ":"))
        outcome = {"audited_updated_twice": True, "tracked_git_prs": len(state["competing_batch_files"]),
                   "overlaps": sorted(paths & all_paths)}
    else:
        outcome = native(paths)
    save("priority.json", outcome)
    after = live_snapshot(packet)
    save("after.json", after)
    print(json.dumps({"mode": mode, "result": outcome, "after": after}, sort_keys=True))
    held = bool(outcome["overlaps"] or not after["owner_unchanged"] or not after["exact_fork"]
            or after["own_prs"] or after["canonical_overlaps"] or after["prerequisite_changes"]
            or after["pending_prs"] or after["signed_paths"])
    save("filing-decision.json", {"eligible": not held, "owner": after["owner"], "read_only": True})
    print("Audit complete. Filing " + ("held by the observed live conditions." if held else "eligible; read-only audit."))


if __name__ == "__main__":
    main()
