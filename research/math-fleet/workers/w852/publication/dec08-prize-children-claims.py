"""Read every current worker claim and both live registries for the three newly compared prize-root children."""
from hashlib import sha1
from pathlib import Path
from datetime import datetime, timezone
import json
import re
import subprocess
import tempfile

TARGETS = ("Erdos114.erdos_114.R1.H2.R1.H3.R1.H4", "Erdos39.erdos_39.R3.H2", "Erdos52.erdos_52.R2.H2.R1.H2")
REPO = "https://github.com/tharunekam/math-work.git"
OUT = Path("worker-claim-evidence")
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


def run():
    current = refs("research/math-fleet/w*")
    if not current:
        raise RuntimeError("empty worker roster")
    guards = {name: refs(name)[name] for name in ("agent-operations", "math-fleet-control")}
    matched, inventories, controls = {target: [] for target in TARGETS}, {}, {}
    with tempfile.TemporaryDirectory() as repo:
        git("init", "--bare", "-q", repo)
        git("-C", repo, "remote", "add", "origin", REPO)
        git("-C", repo, "config", "remote.origin.promisor", "true")
        git("-C", repo, "config", "remote.origin.partialclonefilter", "blob:none")
        all_heads = {**current, **guards}
        shas = sorted(set(all_heads.values()))
        for i in range(0, len(shas), 45):
            git("-C", repo, "fetch", "-q", "--no-tags", "--depth=1", "--no-write-fetch-head",
                "--filter=blob:none", "--stdin", "origin", data=("\n".join(shas[i:i+45])+"\n").encode())
        objects = {}
        for branch, head in current.items():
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
                if not re.search(r"(claim|lease|^state[.-]|^active[.-]|^assignment|^task[.-]|^checkpoint[.-])", name):
                    continue
                if not name.endswith((".json", ".jsonl", ".md", ".txt", ".tsv", ".csv", ".yaml", ".yml")):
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
            for target in TARGETS:
                offset = text.casefold().find(target.casefold())
                if offset >= 0:
                    matched[target].append({"blob": oid, "locations": locations,
                        "context": text[max(0,offset-100):offset+len(target)+120]})
        for branch, path in [("agent-operations", "research/agent-operations/CONTROL.json"),
                             ("math-fleet-control", "research/math-fleet/CONTROL.json")]:
            head = guards[branch]
            oid = git("-C", repo, "rev-parse", head + ":" + path).decode().strip()
            blob = read_blob(repo, oid)
            state = json.loads(blob)
            table = state["tasks" if branch == "agent-operations" else "targets"]
            controls[branch] = {"head": head, "path": path, "blob": oid,
                                "exact": {target: {key: table[key] for key in
                                    (target, "lefttosolve:" + target) if key in table} for target in TARGETS}}
    end_refs = refs("research/math-fleet/w*")
    moved = {name: head for name,head in end_refs.items() if current.get(name) != head}
    result = {"targets": TARGETS, "finished": datetime.now(timezone.utc).isoformat(),
              "worker_heads": current, "workers": len(current), "distinct_claim_blobs": len(objects),
              "claim_locations": sum(map(len,inventories.values())), "inventory": inventories,
              "matching_claim_text": matched, "operations": controls,
              "worker_refs_moved_during_read": moved}
    (OUT / "current-claims.json").write_text(json.dumps(result, indent=2)+"\n")
    summary = {k: result[k] for k in ("targets", "workers", "distinct_claim_blobs",
        "claim_locations", "matching_claim_text", "operations", "worker_refs_moved_during_read")}
    print(json.dumps(summary, indent=2), flush=True)

if __name__ == "__main__":
    run()
