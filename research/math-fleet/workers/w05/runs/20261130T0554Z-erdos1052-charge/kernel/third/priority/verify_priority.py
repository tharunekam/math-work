"""Verify the emitted permutation independently from its generator and schedule."""

from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import re


HERE = Path(__file__).resolve().parent
PARENT = HERE.parent
FULL_ID = "Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H1.R1.H2"
STATE = rb"dependencies(\d+) (\d+) (\d+) (\d+) \[([0-9, ]+)\] (\d+)"


def literal_state(groups):
    idx, depth, b, D, fs, i, j = groups
    return int(idx), [int(depth), int(b), int(D), [int(x) for x in fs.split(b",")], int(i)], int(j)


def parse_source(content, plan):
    paragraphs = content.split(b"\n\n")
    begins = [n for n, p in enumerate(paragraphs) if re.match(rb"^private def dependencies\d+ :", p)]
    assert len(begins) == 55 and all(y == x + 3 for x,y in zip(begins,begins[1:]))
    own = {}
    for offset in begins:
        tree, check, store = paragraphs[offset:offset+3]
        header = re.fullmatch(rb"private def dependencies(\d+) : ChargeAnchorTree :=\n  (.+)", tree)
        idx = int(header[1])
        row = plan[idx]
        tree_text = header[2]
        tokens = re.findall(rb"[()]|\.node|\.empty|storedAnchor\d+", tree_text)
        assert b"".join(tokens) == b"".join(tree_text.split())
        used = []
        pointer = 0

        def consume(low, high):
            nonlocal pointer
            tag = tokens[pointer]
            pointer += 1
            if tag == b".empty": return 0
            assert tag == b"(" and tokens[pointer] == b".node"
            child = int(tokens[pointer+1].removeprefix(b"storedAnchor"))
            pointer += 2
            assert child in own
            cursor = plan[child]["entry"][-1]
            assert low < cursor < high
            left_height = consume(low, cursor)
            used.append(child)
            right_height = consume(cursor, high)
            assert abs(left_height - right_height) <= 1 and tokens[pointer] == b")"
            pointer += 1
            return max(left_height,right_height) + 1

        height = consume(-1, 978911)
        assert pointer == len(tokens) and used == row["immediate_dependency_ids_in_replay_order"]
        assert height <= 3 and len(used) <= 5
        check_head = (b"set_option maxHeartbeats 2000000000 in\nset_option maxRecDepth 1000000 in\n"
                      + f"private theorem componentCheck{idx} :\n    replayWithCache ".encode())
        assert check.startswith(check_head)
        m = re.fullmatch(STATE + rb" = some (\d+) := by\n  decide \+kernel", check[len(check_head):])
        assert literal_state(m.groups()) == (idx, row["entry"], row["terminal_cursor"])
        if idx:
            prefix = f"private def storedAnchor{idx} : ChargeAnchor :=\n  checkedChargeAnchor ".encode()
        else:
            assert store.startswith(b"private theorem cachedRootSupported :\n")
            prefix = store.split(b"  replayWithCache_sound ")[0] + b"  replayWithCache_sound "
        assert store.startswith(prefix)
        m = re.fullmatch(STATE + rb" (\d+) componentCheck" + str(idx).encode(), store[len(prefix):])
        assert literal_state(m.groups()) == (idx, row["entry"], row["terminal_cursor"])
        own[idx] = [tree, check, store]
    assert list(own)[-1] == 0
    return paragraphs[:begins[0]], own, paragraphs[begins[-1]+3:]


def schedule_units(ordered, plan):
    done, todo = set(), list(ordered)
    events = []
    t = 0
    while len(done) < len(ordered):
        done.update(node for at, node in events if at == t)
        events = [(at, node) for at, node in events if at > t]
        ready = [i for i in todo if done.issuperset(plan[i]["immediate_dependency_ids_in_replay_order"])]
        for i in ready[:2-len(events)]:
            events.append((t + plan[i]["residual_work"]["all_fast_iterations"], i))
            todo.remove(i)
        if events: t = min(at for at, _ in events)
        else: assert not todo
    return t


def main():
    graph = json.loads((PARENT.parent / "HIERARCHICAL-PARTITIONS.json").read_text())
    part = next(p for p in graph["partitions"] if p["cap"] == 512)
    plan = {r["anchor_preorder_id"]: r for r in part["components_in_dependency_first_order"]}
    parent = {j: i for i, r in plan.items() for j in r["immediate_dependency_ids_in_replay_order"]}
    assert len(parent) == 54
    weight = {}
    for i in plan:
        chain = [i]
        while chain[-1] != 0:
            p = parent[chain[-1]]
            assert p not in chain
            chain.append(p)
        weight[i] = sum(plan[j]["residual_work"]["all_fast_iterations"] for j in chain)
    stable = {i: n for n, i in enumerate(plan)}
    expected_order = sorted(plan, key=lambda i: (-weight[i], stable[i]))
    observations = []
    for mode, original_path, new_path, original_sha in (
        ("exact", PARENT / "exact" / (FULL_ID + ".lean"), HERE / "exact" / (FULL_ID + ".lean"),
         "f69d741959ba4cb9386af0314f1d31f924ff803773443a79f3c00b0115e7812b"),
        ("fixture", PARENT / "fixture/HierarchicalCap512Fixture.lean", HERE / "fixture/HierarchicalCap512PriorityFixture.lean",
         "1d92f33af1725a1bfc51b7e441d97ffcd4fb8e2a08f2c265fb3efc5ab37fd473")):
        original, new = original_path.read_bytes(), new_path.read_bytes()
        assert sha256(original).hexdigest() == original_sha and len(original) == len(new) < 524288
        head, source, end = parse_source(original, plan)
        new_head, changed, new_end = parse_source(new, plan)
        assert (head, end) == (new_head, new_end) and list(source) == list(plan)
        assert list(changed) == expected_order and list(source) != list(changed)
        original_chunks = [b"\n\n".join(x) for x in source.values()]
        changed_chunks = [b"\n\n".join(x) for x in changed.values()]
        assert Counter(original_chunks) == Counter(changed_chunks)
        assert all(source[i] == changed[i] for i in source)
        rebuilt = b"\n\n".join(head + [p for i in expected_order for p in source[i]] + end)
        assert rebuilt == new
        assert original_path.read_bytes() == original
        observations.append({"mode": mode, "source_bytes": len(new), "old_sha256": original_sha,
            "new_sha256": sha256(new).hexdigest(), "component_blocks": len(source),
            "unchanged_component_multiset_sha256": sha256(b"".join(sorted(sha256(b).digest() for b in original_chunks))).hexdigest(),
            "unchanged_prefix_sha256": sha256(b"\n\n".join(head)).hexdigest(),
            "unchanged_suffix_sha256": sha256(b"\n\n".join(end)).hexdigest()})
    total = sum(r["residual_work"]["all_fast_iterations"] for r in plan.values())
    old_units, new_units = schedule_units(list(plan),plan), schedule_units(expected_order,plan)
    ratio = 79.4 / 35220
    assert total == 1319674
    generation = json.loads((HERE / "PRIORITY-ORDER.json").read_text())
    assert generation["priority_order"] == expected_order
    assert generation["projection"]["current_order_finite_seconds"] == round(old_units * ratio,3)
    assert generation["projection"]["priority_order_finite_seconds"] == round(new_units * ratio,3)
    report = {"check": "PASS", "scope": "Static source and scheduling model audit; no Lean invocation.",
              "artifact_checks": observations, "recomputed_states_and_stored_witnesses_per_source": 55,
              "verified_immediate_dependency_edges_per_source": len(parent), "full_iteration_count": total,
              "all_binary_trees_search_sorted_and_height_balanced": True, "every_prerequisite_precedes_use": True,
              "exact_root_last": expected_order[-1] == 0, "priority_order": expected_order,
              "old_schedule_iteration_units": old_units, "new_schedule_iteration_units": new_units,
              "old_model_seconds": round(old_units * ratio,3), "new_model_seconds": round(new_units * ratio,3),
              "verification_script_sha256": sha256(Path(__file__).read_bytes()).hexdigest()}
    (HERE / "PRIORITY-VERIFICATION.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({k: v for k,v in report.items() if k != "priority_order"}))


if __name__ == "__main__":
    main()
