"""Independently match exact witness traversal, component ownership and cursor aliases."""

from collections import Counter, defaultdict
from dataclasses import dataclass, field
from hashlib import sha256
import json
from pathlib import Path


HERE = Path(__file__).resolve().parent
SESSION = HERE.parents[1]
REPLAY = HERE / "audit_fused_cutoff_independent.py"
PLAN = HERE.parent / "compact/partition/HIERARCHICAL-PARTITIONS.json"
CACHE = SESSION / "erdos1052-soundness/CacheReplay.lean.inc"
REPORT = HERE / "HIERARCHICAL-ANCHOR-INDEPENDENT.json"


def file_hash(path):
    return sha256(path.read_bytes()).hexdigest()


@dataclass
class Visit:
    parent: int | None
    entry: list
    header: int | None = None
    finish: int | None = None
    after: int | None = None
    children: list = field(default_factory=list)


def capture_independent_replay():
    assert file_hash(REPLAY) == "648504194cd82cee7021246aa9e6b5e5096fc919cd3bf621d06f33e2f8922f98"
    raw = REPLAY.read_text().split('    result={"verdict":', 1)[0]
    edits = {
        '        report["all_visited_entries"] += 1': '        node = enter(l,b,D,fs,start)\n        report["all_visited_entries"] += 1',
        '            return start\n        nrows': '            finish(node,start,start)\n            return start\n        nrows',
        '        next_pos = start+16+len(fs)*r': '        next_pos = start+16+len(fs)*r\n        header = next_pos',
        '        return next_pos\n\n    end=': '        finish(node,header,next_pos)\n        return next_pos\n\n    end=',
    }
    for old, new in edits.items():
        assert raw.count(old) == 1
        raw = raw.replace(old, new)
    nodes, stack = [], []

    def enter(depth, b, D, fs, start):
        idx = len(nodes)
        parent = stack[-1] if stack else None
        nodes.append(Visit(parent, [depth, b, D, list(fs), start]))
        if parent is not None:
            nodes[parent].children.append(idx)
        stack.append(idx)
        return idx

    def finish(idx, header, end):
        assert stack.pop() == idx
        nodes[idx].header, nodes[idx].finish, nodes[idx].after = header, end, len(nodes)

    context = {"__file__":str(REPLAY), "__name__":"independent_anchor_capture_module",
               "enter": enter, "finish": finish}
    exec(compile(raw, str(REPLAY), "exec"), context)
    context["main"]()
    assert not stack
    return nodes


def coalesce(spans):
    merged = []
    for lo, hi in spans:
        assert lo < hi
        if merged and lo == merged[-1][1]:
            merged[-1][1] = hi
        else:
            assert not merged or merged[-1][1] < lo
            merged.append([lo, hi])
    return merged


def audit():
    assert file_hash(PLAN) == "318e49e2bdb9b9aa7c5e2ee76c14d8f58dbdafb34088a317adda97d4021f24e6"
    selected = [p for p in json.loads(PLAN.read_text())["partitions"] if p["cap"] == 512]
    assert len(selected) == 1
    plan = selected[0]
    rows = plan["components_in_dependency_first_order"]
    assert len(rows) == 55 and rows[-1]["anchor_preorder_id"] == 0
    by_id = {a["anchor_preorder_id"]: a for a in rows}
    assert len(by_id) == 55
    nodes = capture_independent_replay()
    assert len(nodes) == 28205 and nodes[0].finish == 978910
    assert nodes[0].entry == [46,43,8388608,[5,13,17,31,43],0]
    owners, members, bits = [], defaultdict(list), defaultdict(list)
    dependencies, charged = defaultdict(list), [0]
    children_total = 0
    ledger = sha256()
    for idx, node in enumerate(nodes):
        start = node.entry[-1]
        assert start <= node.header <= node.finish
        children_total += len(node.children)
        cursor = node.header
        for child_id in node.children:
            child = nodes[child_id]
            assert child.parent == idx and child.entry[-1] == cursor
            cursor = child.finish
        assert cursor == node.finish
        assert node.header > start or not node.children
        charged.append(charged[-1] + int(node.header > start))
        ancestor = owners[node.parent] if node.parent is not None else None
        if idx in by_id and idx != 0:
            assert ancestor is not None
            dependencies[ancestor].append(idx)
        owner = idx if idx in by_id else ancestor
        assert owner is not None
        owners.append(owner)
        members[owner].append(idx)
        if node.header > start:
            bits[owner].append((start,node.header))
        ledger.update((json.dumps([idx, node.parent, node.entry, node.header, node.finish, owner],
                                 separators=(",", ":")) + "\n").encode())
    assert children_total == len(nodes)-1
    assert coalesce(sorted(s for spans in bits.values() for s in spans)) == [[0,978910]]
    assert charged[-1]==20960 and len(nodes)-charged[-1]==7245
    assert ledger.hexdigest() == plan["ownership_ledger_sha256"]
    recorded, aliases, stages = set(), [], Counter()
    # Re-run the actual dependency decision from each parent against the independent
    # DFS. An exact hit skips all descendant visits, and only that complete state.
    for component in rows:
        idx = component["anchor_preorder_id"]
        node = nodes[idx]
        deps = dependencies[idx]
        assert node.entry == component["entry"] and node.finish == component["terminal_cursor"]
        assert charged[node.after]-charged[idx] == component["full_subtree_rows"]
        assert deps == component["immediate_dependency_ids_in_replay_order"]
        assert all(j in recorded for j in deps)
        stage = 1+max((by_id[j]["stage"] for j in deps), default=-1)
        assert stage == component["stage"]
        stages[stage] += 1
        assert coalesce((j,j+1) for j in members[idx]) == component["residual_preorder_intervals"]
        assert coalesce(bits[idx]) == component["residual_bit_intervals"]
        assert len(bits[idx]) == component["residual_work"]["charge_rows"] <= 512
        assert len(members[idx])-len(bits[idx]) == component["residual_work"]["direct_recursive_entries"]
        cached = {nodes[d].entry[-1]:d for d in deps}
        assert len(cached) == len(deps)
        found, rechecked, collision = [], [], []
        visit = idx
        while visit < node.after:
            current = nodes[visit]
            candidate = cached.get(current.entry[-1])
            if candidate is not None:
                stored = nodes[candidate]
                if current.entry == stored.entry:
                    assert visit == candidate and current.finish == stored.finish
                    assert current.header > current.entry[-1]
                    found.append(candidate)
                    visit = current.after
                    continue
                collision.append(visit)
                assert current.header == current.finish == current.entry[-1]
                aliases.append({"component":idx,"direct_visit":visit,
                                "charged_anchor":candidate,"start":current.entry[-1]})
            rechecked.append(visit)
            visit += 1
        assert found == deps and rechecked == members[idx]
        assert len(collision) == component["same_cursor_other_state_encounters"]
        recorded.add(idx)
    assert len(recorded) == len(by_id)
    assert sum(len(x) for x in dependencies.values()) == 54
    assert {s:n-int(s==7) for s,n in stages.items() if s<7} == {int(k):v for k,v in plan["anchors_by_stage"].items()}
    report = {
        "scope":"Independent exact-data native replay and static generic source review. Root kernel replay and official acceptance are pending.",
        "inputs_sha256":{p.name:file_hash(p) for p in (REPLAY,PLAN,CACHE)},
        "independent_engine":"Recomputed all admitted children from emitted production packed literals by explicit mask enumeration, proper-divisor tests and exact integer row arithmetic; added observation of entry, parent, charged header and exit without changing any accepted step. No calls to the partitioner's profile/search.",
        "root":nodes[0].entry,"root_end":nodes[0].finish,"components":len(recorded),"nonroot_anchors":54,
        "immediate_dependency_edges":54,"earlier_only":True,"stages_including_root":dict(sorted(stages.items())),
        "root_residual_charged_rows":len(bits[0]),"max_nonroot_residual_charged_rows":max(len(bits[i]) for i in by_id if i),
        "full_coverage":{"all_visits":len(nodes),"positive_bit_headers":charged[-1],
                         "zero_bit_direct_visits":len(nodes)-charged[-1],"bits":978910,
                         "pruned_subtrees_exactly_once":54,"ownership_ledger_sha256":ledger.hexdigest()},
        "cursor_aliases_rejected":len(aliases),"cursor_alias_examples":aliases[:5],
        "generic_lookup":"Matches ordered factor list, depth, b, D and incoming cursor. On an exact hit the proof travels from the stored Supported value by equality. The finish cursor is the stored output and the lookup-entry theorem fixes it; the actual dependency and terminal spans above establish the tape correspondence.",
        "direct_and_depth":"Depth zero always returns none. A direct positive-depth state returns its input cursor on a cache hit or miss. Every actual cache entry owns a positive-length charged header.",
        "acyclicity":"Each immediate child is a proper DFS descendant, has a strictly lower dependency stage, appears before the parent in the manifest and is checked exactly once by its parent. Baseline already proves direct and row-successor obligations on cache misses.",
        "kernel_result":None,"official_acceptance":None,
    }
    REPORT.write_text(json.dumps(report,indent=2)+"\n")
    print(json.dumps(report,indent=2))


if __name__=="__main__":
    audit()
