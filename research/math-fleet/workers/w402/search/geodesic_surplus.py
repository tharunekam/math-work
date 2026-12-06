"""Measure the all-geodesics high-edge obstruction against the exact distance-six certificate."""
from collections import deque
import gzip
import hashlib
import json
from pathlib import Path
import re
import sys


def field(data, offset, width):
    return (data >> offset) & ((1 << width) - 1)


def variable(data):
    zero_count = (data & -data).bit_length() - 1 if data else 64
    width = min(zero_count, 64)
    tail = data >> (width + 1)
    return (1 << width) + field(tail, 0, width) - 1, tail >> width


def table(source, name, width):
    definition, = re.findall(rf"^private def {name}Data : ℕ := (0x[0-9a-f]+)$", source, re.M)
    value = int(definition, 16)
    return lambda i: field(value, i * width, width)


def already_closed(neighbors, pivot, vertex):
    left = sorted(set(neighbors[pivot]) | {vertex})
    right = sorted(set(neighbors[vertex]) | {pivot})
    for label, values in [(pivot, left), (vertex, right)]:
        if label < 2 and len(values) >= 3:
            return True
        if values[0] < 2 and len(values) >= 4:
            return True
    return any(x != vertex and y != pivot and y in neighbors[x]
               for x in neighbors[pivot] for y in neighbors[vertex])


def packed_rows(source):
    block_length = table(source, "blockLength", 162)
    block_start = table(source, "blockStart", 18)
    basis = table(source, "base", 209)
    group_presence = table(source, "groupPresence", 32)
    guard_start = table(source, "firstGuardRow", 10)
    guard_neighbors = table(source, "guardPresence", 21)
    literal, = re.findall(r"^private def blockData : ℕ := (0x[0-9a-f]+)$", source, re.M)
    blocks = int(literal, 16)
    rows = []
    for index in range(1049):
        block, slot = divmod(index, 16)
        header = block_length(block)
        width, sizes = header % 16, header // 16
        offset = block_start(block) + sum(field(sizes, j * width, width) for j in range(slot))
        # rowBlock truncates the payload at the next block before finiteRowWord extracts a row.
        remaining = max(0, block_start(block + 1) - offset)
        raw = field(blocks, offset, min(field(sizes, slot * width, width), remaining))
        gap = (raw & -raw).bit_length() - 1
        order = 21 - gap
        changes, tail = variable(raw >> (gap + 1))
        edge_bits = field(basis(index // 32), 0, order * (order - 1) // 2)
        delta = 0
        for j in range(changes):
            delta |= 1 << field(tail, 8 * j, 8)
        edge_bits ^= delta
        tail >>= 8 * changes
        neighbors = [[] for _ in range(order + 1)]
        edges = []
        for a in range(order):
            for b in range(a):
                if field(edge_bits, a * (a - 1) // 2 + b, 1):
                    edges.append([a, b])
                    neighbors[a].append(b)
                    neighbors[b].append(a)
        eligible = [v for v in range(order) if len(neighbors[v]) < (2 if v < 2 else 3)]
        pivot_width = (len(eligible) - 1).bit_length()
        pivot = eligible[field(tail, 0, pivot_width)]
        tail >>= pivot_width
        known = set(neighbors[pivot])
        extra = 0 if pivot < 2 else max(0, 2 - len(known))
        seen = sorted(known | {field(tail, 5 * j, 5) for j in range(extra)})
        tail >>= 5 * extra
        group, bit = divmod(index, 32)
        presence = group_presence(group)
        mask = 0
        if field(presence, bit, 1):
            mask = guard_neighbors(guard_start(group) + field(presence, 0, bit).bit_count())
        actions = []
        for vertex in range(order + (order < 21)):
            child = None
            if vertex != pivot and vertex not in seen and not already_closed(neighbors, pivot, vertex):
                if not tail & 1:
                    tail >>= 1
                else:
                    tag, tail = tail & 7, tail >> 3
                    if tag == 7:
                        _, tail = variable(tail >> 5)
                    elif tag != 3:
                        distance, tail = variable(tail)
                        child = max(0, index - 1 - distance)
                        if tag == 1:
                            count, tail = tail & 31, tail >> 5
                            changed_names = field(tail, 0, count).bit_count()
                            tail >>= count + 5 * changed_names
            actions.append(None if field(mask, vertex, 1) else child)
        if tail:
            raise ValueError(f"unconsumed row bits at {index}")
        rows.append([order, edges, pivot, seen, actions])
    return rows


def obstruction(order, edges, distance):
    neighbors = [[] for _ in range(order)]
    for x, y in edges:
        neighbors[x].append(y)
        neighbors[y].append(x)
    for x, y in edges:
        if min(len(neighbors[x]), len(neighbors[y])) < 4:
            continue
        depth = {0: 0}
        queue = deque([0])
        while queue:
            u = queue.popleft()
            if depth[u] == distance:
                continue
            for v in neighbors[u]:
                if v in depth or (u, v) == (x, y) or (u, v) == (y, x):
                    continue
                if v == 1:
                    return True
                depth[v] = depth[u] + 1
                queue.append(v)
    return False


def measure(rows, distance, use_obstruction):
    pending = [len(rows) - 1]
    visited = set()
    branches = closed = removed = live = 0
    while pending:
        index = pending.pop()
        if index in visited:
            continue
        visited.add(index)
        order, edges, pivot, seen, actions = rows[index]
        for vertex in range(order + (order < 21)):
            if vertex == pivot or vertex in seen:
                continue
            branches += 1
            action = actions[vertex]
            child = action if type(action) is int else action.get("row") if isinstance(action, dict) else None
            if use_obstruction and obstruction(max(order, vertex + 1), edges + [[pivot, vertex]], distance):
                closed += 1
                removed += child is not None
            elif child is not None:
                if child >= index:
                    raise ValueError("forward reference in proof")
                live += 1
                pending.append(child)
    return {"reachable": len(visited), "extensions": branches, "ruled_out": closed,
            "ruled_out_references": removed, "live_references": live}


def main(worker):
    source = next((worker / "corrected-packet/proofs").glob("*.R1.H4.R1.H2.R1.H1.lean"))
    raw = source.read_bytes()
    if hashlib.sha256(raw).hexdigest() != "51b48acd112f2ba066c9b6125bb8dc63d236c43c0413883885a102230327f28a":
        raise ValueError("distance-six public source changed")
    six = packed_rows(raw.decode())
    inputs = {"official-six": (6, six)}
    for d in (5, 6):
        graph = json.loads(gzip.decompress((worker / f"search/certificates/near-distance{d}.json.gz").read_bytes()))
        if graph["distance"] != d or graph["root"] != len(graph["rows"]) - 1:
            raise ValueError("original census changed")
        inputs[f"original-{d}"] = d, graph["rows"]
    result = {label: {"baseline": measure(rows, d, False), "with_obstruction": measure(rows, d, True)}
              for label, (d, rows) in inputs.items()}
    expected = json.loads((worker / "checker/geodesic-high-edge-census.json").read_bytes())["counts"]
    if result != expected:
        raise ValueError("counts differ from the independently computed physical search")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
