import json
from pathlib import Path

CHECKS_PER_RUN = 6

def waiting_for_prerequisite(row, upstream_files, staged):
    prerequisite = row.get("prerequisite_path")
    return bool(prerequisite and prerequisite not in upstream_files and prerequisite not in staged)


def check_inputs(requested, upstream_files, *, limit=CHECKS_PER_RUN):
    available = {row["path"]: row for row in requested}
    selected = {}
    for path, row in available.items():
        if path in selected:
            continue
        group = row.get("paired_paths", [path])
        needed = [member for member in group if member == path or member not in upstream_files]
        if any(member not in available for member in needed) or len(selected.keys() | set(needed)) > limit:
            continue
        staged = set(selected)
        for member in needed:
            if waiting_for_prerequisite(available[member], upstream_files, staged):
                break
            staged.add(member)
        else:
            selected.update((member, available[member]) for member in needed)
    return selected.values()



plan = json.loads(Path(__file__).with_name("inputs.json").read_text())
rows = plan["rows"]
group = plan["group"]
root = plan["root"]
requested = [dict(r, paired_paths=group) if r["path"] in group else r for r in rows if r["path"] != root]

def actual_selection(upstream):
    available = [r for r in requested if r["path"] not in upstream]
    staged = {r["path"] for r in available}
    unblocked = [r for r in available if not waiting_for_prerequisite(r,upstream,staged)]
    return [r["path"] for r in check_inputs(unblocked,upstream)]

before = actual_selection(set())
after = actual_selection({root})
assert before == []
assert all(p in after for p in group)
assert len(after) == 6
assert after[2:] == group
assert len(set(after)) == len(after)
partial = actual_selection({root,group[0]})
assert all(p in partial for p in group[1:])
result = {"original_signed_ancestor":root,"current_missing_ancestor_selection":before,"selection_after_canonical_ancestor":after,"selection_after_first_group_reduction_is_canonical":partial,"existing_checker_budget":6,"new_group":group,"result":"PASS"}
Path(__file__).with_name("result.json").write_text(json.dumps(result,indent=2)+"\n")
print(json.dumps(result,indent=2))

