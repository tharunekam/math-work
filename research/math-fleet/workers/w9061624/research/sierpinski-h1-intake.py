"""Read live filing order and Git ownership for the Sierpinski exceptional residue."""
import concurrent.futures
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time
import urllib.parse
from datetime import datetime, timezone

ROOT = "SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture"
TARGET = ROOT + ".R1.H2.R2.H1"
SIBLING = ROOT + ".R1.H2.R2.H2"
RESULT = Path("result")
RESULT.mkdir(exist_ok=True)
PROOFS = ["proofs/" + item + ".lean" for item in (ROOT, ROOT + ".R1.H2", TARGET)]
PATHS = PROOFS + [f"reductions/{TARGET}.R{i}.lean" for i in range(1, 5)]
SCOPE = re.compile(re.escape(TARGET) + r"(?![A-Za-z0-9_])", re.IGNORECASE)


def timestamp():
    return datetime.now(timezone.utc).isoformat()


def save(name, data):
    (RESULT / name).write_text(json.dumps(data, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")


def get(url, github=False):
    headers = ["-H", "User-Agent: open-math-fleet-priority-reader"]
    if github:
        headers += ["-H", "Authorization: Bearer " + os.environ["GH_TOKEN"]]
    run = subprocess.run(["curl", "--fail", "--silent", "--show-error", "--location",
                          "--max-time", "40", "--retry", "2", *headers, url],
                         check=True, stdout=subprocess.PIPE, text=True)
    return json.loads(run.stdout)


def site():
    host = "https://www.lefttosolve.com/api/"
    paths = ",".join(PATHS)
    tagged = [(name, host + route + "?" + urllib.parse.urlencode(options)) for name, route, options in [
        ("signed", "queue", {"view": "earliest", "paths": paths}),
        ("public-all", "pending", {"view": "earliest", "by": "longvvy", "paths": paths}),
        ("public-others", "pending", {"view": "earliest", "by": "tharunekam", "paths": paths}),
        ("sibling-signed", "queue", {"view": "earliest", "paths": "proofs/" + SIBLING + ".lean"}),
    ]]
    tagged += [("desk", host + "problems/" + TARGET)]
    def one(args):
        name, url = args
        data = get(url)
        if name == "desk":
            assert data["id"] == TARGET and all(k in data for k in ("solved", "refuted", "blocked", "liveAgents"))
            print("DESK", {k: data[k] for k in ("id", "solved", "refuted", "blocked", "liveAgents")}, flush=True)
        else:
            assert isinstance(data["earliest"], dict)
            print("ORDER", name, json.dumps(data["earliest"], separators=(",", ":")), flush=True)
        save(name + ".json", {"fetched_at": timestamp(), "url": url, "data": data})
    with concurrent.futures.ThreadPoolExecutor(5) as pool:
        list(pool.map(one, tagged))
    brief = subprocess.check_output(["curl", "-fsSL", "--max-time", "40", "--retry", "2",
                                      "https://www.lefttosolve.com/p/" + TARGET + "/agent.txt"])
    assert TARGET.encode() in brief
    (RESULT / "agent-brief.txt").write_bytes(brief)
    for repo in ("tharunekam", "lefttosolve2"):
        qry = urllib.parse.urlencode({"q": f'repo:{repo}/open-math-agents is:pr "{TARGET}"', "per_page": 100})
        found = get("https://api.github.com/search/issues?" + qry, github=True)
        save(repo + "-search.json", {"count": found["total_count"], "records": [
            {"number": i["number"], "state": i["state"], "title": i["title"], "body": i["body"]} for i in found["items"]]})
    print("Site checkpoint complete", timestamp(), flush=True)


def git(repo, *args, data=None):
    return subprocess.check_output(["git", "-c", "protocol.version=2", "-c", "gc.auto=0",
                                    "--git-dir=" + str(repo), *args], input=data, timeout=240)


def initial(local, owner):
    local = Path(local + ".git")
    subprocess.run(["git", "init", "--quiet", "--bare", str(local)], check=True)
    git(local, "remote", "add", "origin", "https://github.com/" + owner + ".git")
    git(local, "config", "remote.origin.promisor", "true")
    git(local, "config", "remote.origin.partialclonefilter", "blob:none")
    return local


def refs(repo, pattern):
    lines = git(repo, "ls-remote", "--heads", "origin", pattern).decode().splitlines()
    ans = {ref.removeprefix("refs/heads/"): sha for sha, ref in (line.split() for line in lines)}
    assert ans
    return ans


def fetch(repo, ids, commits):
    ids = sorted(set(ids))
    for i in range(0, len(ids), 55):
        part = ("\n".join(ids[i:i+55]) + "\n").encode()
        extra = ["--filter=blob:none", "--depth=1"] if commits else ["--no-filter"]
        git(repo, "-c", "fetch.negotiationAlgorithm=noop", "fetch", "--quiet", "--no-tags",
            "--no-write-fetch-head", *extra, "--stdin", "origin", data=part)


def worker():
    repo = initial("claims", "tharunekam/math-work")
    control_rows = {}
    for branch, path, field in [
        ("agent-operations", "research/agent-operations/CONTROL.json", "tasks"),
        ("math-fleet-control", "research/math-fleet/CONTROL.json", "targets"),
    ]:
        tip = refs(repo, "refs/heads/" + branch)[branch]
        fetch(repo, [tip], True)
        blob = git(repo, "rev-parse", tip + ":" + path).decode().strip()
        fetch(repo, [blob], False)
        data = json.loads(git(repo, "cat-file", "blob", blob))
        control_rows[branch] = {"tip": tip, "blob": blob, "matches": {
            k: v for k, v in data[field].items() if ROOT.lower() in k.lower()
        }}
    save("control-owners.json", control_rows)
    rows = refs(repo, "refs/heads/research/math-fleet/w*")
    save("worker-refs.json", rows)
    fetch(repo, rows.values(), True)
    objects = {}
    for name, sha in rows.items():
        worker = re.match(r"w[0-9]+", name.rsplit("/", 1)[-1]).group()
        folder = "research/math-fleet/workers/" + worker
        for item in git(repo, "ls-tree", "-r", "-z", sha, "--", folder).split(b"\0"):
            if not item:
                continue
            meta, path = item.decode().split("\t", 1)
            if re.search(r"claim|state|status|reservation|handoff", path, re.IGNORECASE):
                objects.setdefault(meta.split()[2], []).append((name, path))
    ids = sorted(objects)
    fetch(repo, ids, False)
    buf = git(repo, "cat-file", "--batch", data=("\n".join(ids) + "\n").encode())
    pos, hits = 0, []
    for sha in ids:
        end = buf.index(b"\n", pos)
        fields = buf[pos:end].split()
        assert fields[0].decode() == sha and fields[1] == b"blob"
        size = int(fields[2])
        body = buf[end+1:end+1+size]
        pos = end + size + 2
        contents = body.decode(errors="replace")
        if SCOPE.search(contents) or ROOT.lower() in contents.lower():
            hits.append({"blob": sha, "locations": objects[sha], "exact": bool(SCOPE.search(contents)),
                         "text": contents[:30000]})
    print("WORKER_CENSUS", len(rows), len(ids), "exact_hits", sum(v["exact"] for v in hits), flush=True)
    save("worker-claims.json", {"fetched_at": timestamp(), "ref_count": len(rows),
                                "claim_blobs": len(ids), "hits": hits})


def fork():
    repo = initial("proofs", "tharunekam/open-math-agents")
    rows = refs(repo, "refs/heads/*")
    save("fork-refs.json", rows)
    fetch(repo, rows.values(), True)
    found = {}
    for sha in set(rows.values()):
        hits = git(repo, "ls-tree", "-r", sha, "--", *PATHS).decode().strip()
        if hits:
            found[sha] = hits
    save("fork-proof-paths.json", {"fetched_at": timestamp(), "refs": len(rows), "heads": len(set(rows.values())),
                                  "path_matches": found})
    print("FORK_CENSUS", len(rows), len(set(rows.values())), len(found), flush=True)
    canon = initial("canon", "lefttosolve2/open-math-agents")
    tip = refs(canon, "refs/heads/main")["main"]
    fetch(canon, [tip], True)
    hits = git(canon, "ls-tree", "-r", tip, "--", *PATHS).decode().strip()
    save("canonical.json", {"main": tip, "exact_or_ancestor_paths": hits})
    print("CANONICAL", tip, hits, flush=True)


{"site": site, "worker": worker, "fork": fork}[sys.argv[1]]()
