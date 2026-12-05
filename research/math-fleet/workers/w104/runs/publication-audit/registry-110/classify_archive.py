"""Bind accepted intake files to canonical main, live priority and earlier open PRs.

Usage: classify_archive.py DIRECTORY
The directory contains the immutable registry/receipt and timestamped service snapshots.
"""
import collections
import json
import sys
from pathlib import Path

directory = Path(sys.argv[1])
def read(name):
    return json.loads((directory / name).read_bytes())
def write(name, data):
    (directory / name).write_text(json.dumps(data, indent=2) + "\n")

manifest = read("registry.json")
archived = read("registered-receipts.json")
current = read("live.json")
open_prs = {row["pr"]: row for row in read("held-prs.json")}
requires = {row["path"]: row for row in archived["records"]}
present = {row["path"]: row for row in current["rows"]}
filed = read("confirmed-open-paths.json")
holds = read("holds.json")["files"]
groups = {member: group for name in ("paired_submissions", "submission_groups")
          for group in manifest[name] for member in group}
assert set(requires) == {r["path"] for r in manifest["files"]}
categories = {}
rows = []
for path, accepted in sorted(requires.items()):
    row = present[path]
    parent = accepted["prerequisite"]
    if parent:
        assert parent == row["parent"]
    kind = row["kind"]
    same = row["canonical"] == row["source_blob"]
    priority = row["queue"] or row["pending"]
    filings = filed.get(path, [])
    verified_open = [n for n in filings if open_prs[n]["state"] == "open" and open_prs[n]["base"] == "main"]
    hold = sorted(set(holds.get(path, [])) & set(verified_open))
    if same:
        reason = "same bytes on canonical main"
    elif row["queue"]:
        reason = "signed site priority"
    elif row["pending"]:
        reason = "site-reported open PR priority"
    elif hold:
        reason = "designated publisher holds this exact earlier open PR"
    elif verified_open:
        reason = "already filed at an open PR"
    elif parent and not row["parent_blob"]:
        reason = "missing official canonical prerequisite"
    else:
        reason = "requires new review"
    rows.append(dict(path=path, kind=kind, canonical=row["canonical"], accepted_source=accepted["source_blob"],
                     parent=parent, canonical_parent=row["parent_blob"] if parent else None,
                     queue=row["queue"], pending=row["pending"], earlier_open_pr=verified_open,
                     designated_hold=hold, paired=groups.get(path), reason=reason))
    categories[path] = reason

# Give every remaining missing prerequisite every possible chance to become available:
# stage every eligible parent, in any group size/order. This is more permissive than
# the production check_inputs limit and ordering. The seed consists only of canonical parents.
pending = {r["path"] for r in rows if categories[r["path"]] in
           {"missing official canonical prerequisite", "requires new review"}}
staged = {p for p, r in present.items() if r["canonical"]}
staged.update(r["canonical_parent"] and r["parent"] for r in rows if r["canonical_parent"])
while True:
    newly = {p for p in pending if not requires[p]["prerequisite"] or requires[p]["prerequisite"] in staged}
    if not newly:
        break
    staged.update(newly)
    pending.difference_update(newly)
unexpected = sorted(p for p in staged if p in categories and categories[p] in
                    {"missing official canonical prerequisite", "requires new review"})
result = dict(canonical=current["head"], observed=current["at"], central=archived["head"],
              registry=archived["registry_blob"], registered=len(rows), source_bytes=archived["source_bytes"],
              groups=len(manifest["submission_groups"]), pairs=len(manifest["paired_submissions"]),
              counts=dict(collections.Counter(categories.values())), potentially_stageable=unexpected, rows=rows)
write("registered-dispositions.json", result)
print(json.dumps({k:v for k,v in result.items() if k!="rows"}))
