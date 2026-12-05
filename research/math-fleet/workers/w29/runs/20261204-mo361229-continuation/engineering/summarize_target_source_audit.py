"""Compare registered problem-family Git blobs in every refreshed PR and fork tree."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import gzip
import json

ROOT = Path("audited-artifacts")
RUN = "47496374624"
EXPECTED = "460d50523f6da93b7a308a47addbac411d33263af87900059d6716b8b5d88d36"
TARGET = "mo-361229"

def read_json(path):
    return json.loads(path.read_bytes())

def require(condition, detail):
    if not condition:
        raise ValueError(detail)

roster_dir = ROOT / "cumulative-released-current-root-bindings"
raw = gzip.decompress((roster_dir / "released-refreshed-roots.json.gz").read_bytes())
require(sha256(raw).hexdigest() == EXPECTED, "Changed refreshed roster")
r = json.loads(raw)
require(r["run"] == RUN and r["delta_complete"] and not r["read_gaps"]
        and not r["missing_commits"], "Incomplete upstream PR refresh")
expected = {v for item in r["rows"].values() for v in item[2:4] if v}
expected.update(v[1] for v in r["fork_heads"].values())
expected.update(v[1] for v in r["merged_trees"].values())
expected.add(r["canonical"][1])
bindings, families, shards = {}, {}, []
all_dirs = set()
for i in range(16):
    directory = ROOT / ("released-source-trees-" + str(i))
    summary = read_json(directory / ("source-summary-" + str(i) + ".json"))
    data = (directory / ("source-trees-" + str(i) + ".json")).read_bytes()
    require(sha256(data).hexdigest() == summary["source_sha256"], "Shard content digest")
    x = json.loads(data)
    require(x["run"] == RUN and x["targets"] == [TARGET] and x["roster_sha256"] == EXPECTED
            and x["shard"] == i and not x["missing_roots"] and not x["missing_directories"],
            "Incomplete or wrong target shard")
    want = {h for h in expected if int(h[0], 16) == i}
    require(set(x["root_bindings"]) == want, "Incomplete root coverage")
    dirs = {d for row in x["root_bindings"].values() for d in row if d}
    require(len(dirs) == x["verified_directory_count"], "Incomplete source-directory coverage")
    bindings.update(x["root_bindings"])
    all_dirs.update(dirs)
    for tr, members in x["families"].items():
        require(tr in dirs and families.get(tr, members) == members, "Inconsistent directory matches")
        families[tr] = members
    shards.append({"shard": i, "roots": len(want), "directories": len(dirs),
                   "sha256": summary["source_sha256"], "finish": x["finish"]})
require(set(bindings) == expected, "Incomplete aggregate coverage")

def family(tree):
    if not tree:
        return {}
    return {kind + "/" + name: blob
            for kind, directory in zip(("proofs", "reductions"), bindings[tree])
            for name, blob in families.get(directory, {}).items()}

prs = []
for number, (head, base, ht, bt, state, merged, fork) in r["rows"].items():
    require(ht and bt, "No head or base tree for PR " + number)
    h, b = family(ht), family(bt)
    delta = {path: blob for path, blob in h.items() if b.get(path) != blob}
    if delta:
        prs.append(dict(number=int(number), head=head, base=base, state=state,
                        merged_at=merged, head_repository=fork, changed_family_files=delta))
merges = {n: family(t) for n, (_, t) in r["merged_trees"].items() if family(t)}
forks = {n: family(t) for n, (_, t) in r["fork_heads"].items() if family(t)}
canonical = family(r["canonical"][1])
result = dict(target=TARGET, audit_run_id=int(RUN), verified_roster_sha256=EXPECTED,
              refresher_cutoff_utc=r["end"], canonical_commit=r["canonical"][0],
              canonical_tree=r["canonical"][1], verified_prs=len(r["rows"]),
              pr_states=dict(Counter(v[4] for v in r["rows"].values())),
              verified_merge_commits=len(r["merged_trees"]), verified_fork_branches=len(r["fork_heads"]),
              unique_root_trees=len(bindings), unique_source_directories=len(all_dirs),
              verified_shards=shards, matched_directories=len(families),
              canonical_overlap=canonical, changed_pr_overlaps=prs, merge_overlaps=merges,
              fork_overlaps=forks, clean=not (prs or merges or forks or canonical))
Path("mo-361229-source-scope.json").write_text(json.dumps(result, indent=2) + "\n")
print(json.dumps({k: v for k, v in result.items() if k != "verified_shards"}, separators=(",", ":")))
require(result["clean"], "A canonical, PR, merge or fork source overlap was found; inspect the archive")
