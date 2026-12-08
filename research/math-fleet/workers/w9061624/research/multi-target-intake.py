"""Read filing order, canonical paths and worker ownership for three exact problem IDs."""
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
SUBJECTS = [ROOT + ".R1.H2.R2.H1", "arxiv-2303.14266", "arxiv-2501.00250"]
RESULT = Path("result")
RESULT.mkdir(exist_ok=True)
PATHS = sorted({"proofs/" + p + ".lean" for p in [ROOT, ROOT + ".R1.H2", *SUBJECTS]}
               | {f"reductions/{p}.R{i}.lean" for p in SUBJECTS for i in range(1, 5)})
NEEDLES = [ROOT.lower(), "2303.14266", "2303-14266", "2501.00250", "2501-00250"]
SCOPE = re.compile("|".join(re.escape(x) for x in SUBJECTS), re.IGNORECASE)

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
    def check(options):
        key, url = options
        try:
            data = get(url)
            if key in SUBJECTS:
                assert data["id"] == key
                print("DESK", key, {k: data[k] for k in ("solved", "refuted", "blocked", "liveAgents")}, flush=True)
            else:
                assert isinstance(data["earliest"], dict)
                print("FILING", key, json.dumps(data["earliest"], separators=(",", ":")), flush=True)
            save(key+".json", {"as_of":timestamp(),"url":url,"data":data})
            return True
        except Exception as error:
            print("INCOMPLETE", key, str(error), flush=True)
            return False
    reqs = [(p, host+"problems/"+p) for p in SUBJECTS]
    reqs.extend((name, host+route+"?"+urllib.parse.urlencode(opt)) for name, route, opt in [
        ("signed","queue",{"view":"earliest","paths":paths}),
        ("public-a","pending",{"view":"earliest","by":"tharunekam","paths":paths}),
        ("public-b","pending",{"view":"earliest","by":"longvvy","paths":paths})])
    with concurrent.futures.ThreadPoolExecutor(4) as pool:
        okay = list(pool.map(check, reqs))
    if not all(okay):
        raise RuntimeError("The labelled intake data is incomplete")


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
            k: v for k, v in data[field].items() if any(needle in json.dumps([k, v]).lower() for needle in NEEDLES)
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
    import gzip
    index = gzip.open(RESULT / "worker-records.jsonl.gz", "wt", encoding="utf-8")
    pos, hits = 0, []
    for sha in ids:
        end = buf.index(b"\n", pos)
        fields = buf[pos:end].split()
        assert fields[0].decode() == sha and fields[1] == b"blob"
        size = int(fields[2])
        body = buf[end+1:end+1+size]
        pos = end + size + 2
        contents = body.decode(errors="replace")
        index.write(json.dumps({"blob":sha,"locations":objects[sha],"text":contents},ensure_ascii=False)+"\n")
        if SCOPE.search(contents) or any(needle in contents.lower() for needle in NEEDLES):
            hits.append({"blob": sha, "locations": objects[sha], "exact": bool(SCOPE.search(contents)),
                         "text": contents[:30000]})
    index.close()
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



def original_author():
    source = initial("original-author", "unbowedgod/open-math-agents")
    rows = refs(source, "refs/heads/*")
    save("original-author-refs.json", rows)
    selected = {ref:sha for ref,sha in rows.items()
                if any(needle in ref.lower() for needle in NEEDLES)}
    print("ORIGINAL_AUTHOR_REFS", len(rows), "matching_names", selected, flush=True)
    if selected:
        fetch(source, selected.values(), True)
        matched = {ref: git(source, "ls-tree", "-r", sha, "--", *PATHS).decode().strip()
                   for ref,sha in selected.items()}
        save("original-author-named-paths.json", matched)
        print("ORIGINAL_NAMED_PATHS", matched, flush=True)


{"site": site, "worker": worker, "fork": fork, "original-author": original_author}[sys.argv[1]]()
