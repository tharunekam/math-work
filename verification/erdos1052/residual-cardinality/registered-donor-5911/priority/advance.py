"""Extend a previously verified LeftToSolve all-author filing receipt chain."""
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import subprocess

root = Path(__file__).resolve().parent
original = root / "all-author-receipts.json"
updated = root / "incremental.json"
baseline = json.loads(original.read_text())
source = json.loads(updated.read_text()) if updated.is_file() else baseline
seq, digest = source["head"]["seq"], source["head"]["hash"]
paths = baseline["paths"]
family = [*source["all_parent_and_descendant"]]
exact = [*source["exact"]]
parent = paths[0].removeprefix("reductions/").removesuffix(".R1.lean")
assert parent.endswith(".R4.H2")
def get(table, **args):
    cmd = ["curl", "-fLsS", "--retry", "2", "--max-time", "30", "-G",
           "-A", "Mozilla/5.0", "-H", "Accept: application/json"]
    for key, val in args.items():
        cmd += ["--data-urlencode", f"{key}={val}"]
    return json.loads(subprocess.check_output([*cmd, f"https://lefttosolve.com/api/{table}"]))
head = get("receipts", limit=1)["head"]
start = seq
assert seq <= head["seq"]
while seq < head["seq"]:
    limit = min(1000, head["seq"] - seq)
    rows = get("receipts", after=seq, limit=limit)["receipts"]
    assert len(rows) == limit
    for row in rows:
        seq += 1
        fields = row["line"].split(" ")
        assert row["seq"] == seq and fields[:2] == ["r1", str(seq)] and fields[-1] == digest
        digest = hashlib.sha256(row["line"].encode()).hexdigest()
        assert digest == row["entryHash"]
        path = fields[4]
        label = path.split("/", 1)[-1].removesuffix(".lean")
        if path in paths or label == parent or label.startswith(parent + "."):
            row = dict(seq=seq, path=path, author=fields[3], received=fields[2], entry_hash=digest)
            family.append(row)
            if path in paths:
                exact.append(row)
assert digest == head["hash"]
q = get("queue", view="earliest", paths=",".join(paths))
assert q["enabled"] and q["live"] and isinstance(q["earliest"], dict)
result=dict(session=baseline["session"],prior_seq=start,extends_initial=baseline["head"],head=head,
            utc=datetime.now(timezone.utc).isoformat(),paths=paths,exact=exact,
            all_parent_and_descendant=family,queue=q)
tmp=updated.with_suffix(".tmp")
tmp.write_text(json.dumps(result,indent=2)+"\n")
tmp.replace(updated)
print("head",seq,"new",seq-start,"family_matches",len(family),"queue",q["earliest"],flush=True)
