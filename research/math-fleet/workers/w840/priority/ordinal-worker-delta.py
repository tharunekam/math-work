"""Revisit changed worker claims and both live guards since the authenticated fleet census."""
from hashlib import sha1
from pathlib import Path
from datetime import datetime, timezone
import json
import re
import subprocess
import tempfile

TARGET = "Erdos601.erdos_601"
REPO = "https://github.com/tharunekam/math-work.git"
ROOT = Path("research/math-fleet/workers/w840/priority")
OUT = Path("prize-601-evidence")
OUT.mkdir(exist_ok=True)


def git(*args, data=None):
    return subprocess.check_output(["git", "-c", "protocol.version=2", *args], input=data, timeout=180)


def refs(pattern):
    return {line[1].removeprefix("refs/heads/"): line[0]
            for line in (row.split() for row in git("ls-remote", "--heads", REPO, pattern).decode().splitlines())}


def digest(data):
    return sha1(f"blob {len(data)}\0".encode() + data).hexdigest()


def read_blob(repo, blob):
    content = git("-C", repo, "cat-file", "blob", blob)
    assert digest(content) == blob
    return content


def hits(value, key=""):
    found = []
    if isinstance(value, dict):
        for name, part in value.items():
            if TARGET.lower() in name.lower():
                found.append({"field": str(name), "value": str(part)[:320]})
            found.extend(hits(part, name))
    elif isinstance(value, list):
        for part in value:
            found.extend(hits(part, key))
    elif isinstance(value, str) and TARGET.lower() in value.lower():
        at = value.lower().index(TARGET.lower())
        found.append({"field": key, "value": value[max(0, at-60):at+len(TARGET)+110]})
    return found


def run():
    baseline_path = (ROOT / "cash-roots.json").as_posix()
    baseline = git("show", "HEAD:"+baseline_path)
    assert digest(baseline) == "6c3fda6ef6e49109bf9a08cce4f953bbdaed7062"
    old = json.loads(baseline)
    current = refs("research/math-fleet/w*")
    changed = {name: oid for name, oid in current.items() if old["worker_heads"].get(name) != oid}
    prior = []
    for r in old["cash_roots"][TARGET]["worker_records"]:
        keep = [loc for loc in r["locations"] if loc[0] in current and loc[0] not in changed]
        if keep:
            prior.append(dict(r, locations=keep))
    guards = {name: refs(name)[name] for name in ("agent-operations", "math-fleet-control")}
    matched, inventories, controls = [], {}, {}
    with tempfile.TemporaryDirectory() as repo:
        git("init", "--bare", "-q", repo)
        git("-C", repo, "remote", "add", "origin", REPO)
        git("-C", repo, "config", "remote.origin.promisor", "true")
        git("-C", repo, "config", "remote.origin.partialclonefilter", "blob:none")
        all_heads = {**changed, **guards}
        shas = sorted(set(all_heads.values()))
        for i in range(0, len(shas), 45):
            git("-C", repo, "fetch", "-q", "--no-tags", "--depth=1", "--no-write-fetch-head",
                "--filter=blob:none", "--stdin", "origin", data=("\n".join(shas[i:i+45])+"\n").encode())
        objects = {}
        for branch, head in changed.items():
            worker = re.match(r"w[0-9]+", branch.rsplit("/", 1)[-1])
            if not worker:
                raise ValueError(branch)
            root = "research/math-fleet/workers/" + worker.group()
            rows = git("-C", repo, "ls-tree", "-r", "-z", head, "--", root)
            entries = []
            for line in filter(None, rows.split(b"\0")):
                hdr, path = line.split(b"\t", 1)
                path = path.decode()
                name = Path(path).name.lower()
                if not re.search(r"(claim|lease|^state[.-]|^active[.-]|^assignment)", name):
                    continue
                if not name.endswith((".json", ".jsonl", ".md", ".txt", ".tsv", ".yaml", ".yml")):
                    continue
                _, typ, oid = hdr.decode().split()
                assert typ == "blob"
                objects.setdefault(oid, []).append([branch, path])
                entries.append([path, oid])
            inventories[branch] = entries
        shas = sorted(objects)
        for i in range(0, len(shas), 80):
            git("-C", repo, "fetch", "-q", "--no-tags", "--no-write-fetch-head", "--no-filter",
                "--stdin", "origin", data=("\n".join(shas[i:i+80])+"\n").encode())
        for oid, locations in objects.items():
            text = read_blob(repo, oid).decode(errors="replace")
            if TARGET.lower() not in text.lower():
                continue
            try:
                found = hits(json.loads(text))
            except ValueError:
                found = [{"field": "text", "value": line[:350]} for line in text.splitlines()
                         if TARGET.lower() in line.lower()]
            matched.append({"blob": oid, "locations": locations, "mentions": found})
        for branch, path in [("agent-operations", "research/agent-operations/CONTROL.json"),
                             ("math-fleet-control", "research/math-fleet/CONTROL.json")]:
            head = guards[branch]
            oid = git("-C", repo, "rev-parse", head + ":" + path).decode().strip()
            blob = read_blob(repo, oid)
            state = json.loads(blob)
            table = state["tasks" if branch == "agent-operations" else "targets"]
            controls[branch] = {"head": head, "path": path, "blob": oid,
                                "exact": {key: table[key] for key in (TARGET, "lefttosolve:" + TARGET) if key in table},
                                "related_keys": [key for key in table if TARGET.lower() in key.lower()]}
    result = {"target": TARGET, "finished": datetime.now(timezone.utc).isoformat(),
              "worker_heads": current, "updated_heads": changed, "unchanged_count": len(current)-len(changed),
              "baseline_source": "6c3fda6ef6e49109bf9a08cce4f953bbdaed7062",
              "unchanged_worker_mentions": prior, "changed_file_inventory": inventories,
              "matched_changed_records": matched, "operations": controls}
    (OUT / "live-worker-claim-delta.json").write_text(json.dumps(result, indent=2)+"\n")
    print("CURRENT_WORKERS", json.dumps({"total": len(current), "changed": len(changed),
          "new_claim_files": sum(map(len, inventories.values())), "unchanged_mentions": prior,
          "changed_mentions": matched, "guards": controls}, ensure_ascii=True), flush=True)

if __name__ == "__main__":
    run()
