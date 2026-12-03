"""Find and verify a common labeled coloring of every marked mobile-C5 probe."""
import json
from pathlib import Path

from probe_compressed_pentagons import coloring, compression, groetzsch, pentagons


def canonical_colorings(graph, k, partial=()):
    vertex = len(partial)
    if vertex == len(graph):
        yield partial
        return
    for a in range(min(k, max(partial, default=-1) + 2)):
        if any(partial[w] == a for w in graph[vertex] if w < vertex):
            continue
        yield from canonical_colorings(graph, k, partial + (a,))


def prepare_probes(graph):
    for cycle in pentagons(graph):
        states, target = compression(graph, cycle)
        index = {state: i for i, state in enumerate(states)}
        core = {v for v, image in states if image is None}
        marked = [
            index[(v, None) if v in core else (v, tuple(sorted(graph[v] & core)))]
            for v in range(len(graph))
        ]
        yield cycle, states, target, marked


def search():
    graph = groetzsch()
    probes = list(prepare_probes(graph))
    assert len(probes) == 31
    for attempt, base in enumerate(canonical_colorings(graph, 4), 1):
        extensions = []
        for cycle, states, target, marked in probes:
            fixed = [-1] * len(states)
            for u, i in enumerate(marked):
                fixed[i] = base[u]
            colors = coloring(target, 4, fixed)
            if colors is None:
                break
            extensions.append({"cycle": list(cycle), "colors": colors})
        else:
            return {
                "palette": list(range(4)),
                "base_colors_in_vertex_order": list(base),
                "cycles_checked": len(probes),
                "base_patterns_examined": attempt,
                "extensions_in_state_order": extensions,
            }
    raise ValueError("No common coloring found")


def verify(certificate):
    graph = groetzsch()
    base = certificate["base_colors_in_vertex_order"]
    assert len(base) == 11 and set(base) == set(range(4))
    assert all(base[u] != base[v] for u, row in enumerate(graph) for v in row)
    probes = {tuple(c): (s, g, m) for c, s, g, m in prepare_probes(graph)}
    records = certificate["extensions_in_state_order"]
    assert len(records) == len(probes) == 31
    assert {tuple(entry["cycle"]) for entry in records} == set(probes)
    for record in records:
        states, target, marked = probes[tuple(record["cycle"])]
        colors = record["colors"]
        assert len(colors) == len(states) and all(a in range(4) for a in colors)
        assert [colors[i] for i in marked] == base
        assert all(colors[u] != colors[v] for u, row in enumerate(target) for v in row)


if __name__ == "__main__":
    result = search()
    verify(result)
    output = Path(__file__).with_name("JOINT_GROETZSCH_COLORINGS.json")
    output.write_text(json.dumps(result, separators=(",", ":")) + "\n")
    print(result["base_colors_in_vertex_order"], result["base_patterns_examined"],
          result["cycles_checked"], flush=True)
