"""Independent, non-searching replay of the marked Grötzsch coloring certificates."""
from itertools import combinations
from pathlib import Path
import hashlib
import json


def main():
    directory = Path(__file__).resolve().parent
    certificate_path = directory / "JOINT_GROETZSCH_COLORINGS.json"
    raw = certificate_path.read_bytes()
    certificate = json.loads(raw)
    edges = set()
    for i in range(5):
        for j in range(i + 1, 5):
            if (i - j) % 5 in (1, 4):
                edges.add(frozenset((i, j)))
                edges.add(frozenset((i + 5, j)))
                edges.add(frozenset((i, j + 5)))
        edges.add(frozenset((i + 5, 10)))
    adjacent = lambda u, v: frozenset((u, v)) in edges
    neighbors = {u: {v for v in range(11) if adjacent(u, v)} for u in range(11)}
    assert len(edges) == 20
    base = certificate["base_colors_in_vertex_order"]
    assert len(base) == 11 and all(type(x) is int and 0 <= x < 4 for x in base)
    assert all(base[u] != base[v] for u, v in combinations(range(11), 2) if adjacent(u, v))
    expected_cycles = {frozenset(C) for C in combinations(range(11), 5)
                       if all(sum(adjacent(u, v) for v in C) == 2 for u in C)}
    rows = certificate["extensions_in_state_order"]
    assert len(rows) == len(expected_cycles) == 31
    assert {frozenset(row["cycle"]) for row in rows} == expected_cycles
    targets = []
    for row in rows:
        cycle = row["cycle"]
        mobile = set(cycle)
        assert len(mobile) == 5
        assert all(adjacent(cycle[i], cycle[(i + 1) % 5]) for i in range(5))
        patch = set().union(*(neighbors[u] for u in mobile)) - mobile
        core = set(range(11)) - patch
        actions = []
        for offset in range(5):
            for sign in (1, -1):
                actions.append({cycle[i]: cycle[(offset + sign * i) % 5] for i in range(5)})
        states = [(u, None) for u in sorted(core)]
        for u in sorted(patch):
            images = set()
            for action in actions:
                images.add(tuple(sorted(action.get(v, v) for v in neighbors[u] & core)))
            states.extend((u, image) for image in sorted(images))
        index = {state: i for i, state in enumerate(states)}
        assert len(index) == len(states)
        target_edges = set()
        for i, j in combinations(range(len(states)), 2):
            u, I = states[i]
            v, J = states[j]
            if I is None and J is None:
                edge = adjacent(u, v)
            elif I is None:
                edge = u in J
            elif J is None:
                edge = v in I
            else:
                edge = adjacent(u, v) and not (set(I) & set(J))
            if edge:
                target_edges.add((i, j))
        ted = lambda i, j: tuple(sorted((i, j))) in target_edges
        assert not any(ted(i, j) and ted(i, l) and ted(j, l)
                       for i, j, l in combinations(range(len(states)), 3))
        colors = row["colors"]
        assert len(colors) == len(states)
        assert all(type(c) is int and 0 <= c < 4 for c in colors)
        assert all(colors[i] != colors[j] for i, j in target_edges)
        for action in actions:
            embedding = []
            for u in range(11):
                key = ((action.get(u, u), None) if u in core else
                       (u, tuple(sorted(action.get(v, v) for v in neighbors[u] & core))))
                embedding.append(index[key])
            assert len(set(embedding)) == 11
            assert all(adjacent(u, v) == ted(embedding[u], embedding[v])
                       for u, v in combinations(range(11), 2))
        marked = [index[(u, None) if u in core else (u, tuple(sorted(neighbors[u] & core)))]
                  for u in range(11)]
        assert [colors[i] for i in marked] == base
        targets.append({"cycle": cycle, "order": len(states), "edges": len(target_edges)})
    receipt = {
        "repository": "tharunekam/open-math-agents",
        "certificate_sha256": hashlib.sha256(raw).hexdigest(),
        "verification_kind": "Independent direct finite certificate replay; no solver or Lean invocation.",
        "base_colors": base,
        "all_31_induced_pentagons_covered": True,
        "actual_induced_embeddings_verified": 310,
        "all_edges_checked_for_same_marked_four_coloring": True,
        "triangle_free_targets": True,
        "targets": targets,
        "asymptotic_statement_proved": False,
    }
    output = directory / "JOINT_COLORING_INDEPENDENT_AUDIT.json"
    output.write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n")
    print(json.dumps({"status": "passed", "targets": 31, "embeddings": 310,
                      "receipt_sha256": hashlib.sha256(output.read_bytes()).hexdigest()}))


if __name__ == "__main__":
    main()
