"""Independently replay every physical call in each bounded graph-growth program."""
import hashlib
import json
from pathlib import Path
import sys

from geodesic_surplus import packed_rows
from pack_growth_bank import read_bank, rows_of_addresses


def members(mask):
    while mask:
        first = mask & -mask
        yield first.bit_length() - 1
        mask ^= first


def neighbors_of(order, edges):
    row = [0] * (order + 1)
    for u, v in edges:
        row[u] |= 1 << v
        row[v] |= 1 << u
    return row


def add_edge(row, u, v):
    extended = row.copy()
    if v == len(extended):
        extended.append(0)
    extended[u] |= 1 << v
    extended[v] |= 1 << u
    return extended


def forbidden_endpoints(row, pivot, candidates, order):
    paths = [0, 0, 0]
    blocked = 0
    maximum = 3 if order < 8 else 7 if order < 16 else 15

    def search(at, used, depth):
        nonlocal blocked
        if depth in (3, 7, 15):
            layer = {3:0, 7:1, 15:2}[depth]
            paths[layer] |= 1 << at
            blocked |= 1 << at
        if depth == maximum or blocked & candidates == candidates:
            return
        for new in members(row[at] & ~used):
            search(new, used | (1 << new), depth + 1)

    if candidates:
        search(pivot, 1 << pivot, 0)
    return blocked, paths


def replay(distance, source, plan, graph, inspect=None):
    import re
    _, nodes, _ = read_bank(source)
    addresses = rows_of_addresses(source, plan)
    fuel, = re.findall(r"private def guard [^\n]*:= (?:shellGrowthGuard|directMatrixGrowthGuard) "
                       r"matrixProgram growthWord (\d+) 21", source)
    fuel = int(fuel)
    stats = {"distance":distance, "starts":0, "states":0, "opcodes":[0]*7, "edges_checked":0,
             "paths3":0, "paths7":0, "paths15":0, "depth":0}

    def check(order, row, address, remaining, origin):
        if not address or not remaining or order > 21:
            raise ValueError(f"infeasible growth instruction at {origin}")
        node = nodes[address]
        tag = node.tag
        stats["states"] += 1
        stats["depth"] = max(stats["depth"], fuel + 1 - remaining)
        stats["opcodes"][tag] += 1
        x, y = node.fields % 32, (node.fields >> 5) % 32
        if x >= order:
            raise ValueError("growth pivot outside named graph")
        required = 2 if x < 2 else 3
        degree = [row[i].bit_count() for i in range(order)]
        if tag == 0:
            if not (distance <= 4 and y < order and row[x] & (1 << y) and min(degree[x], degree[y]) >= 4):
                raise ValueError("high-degree edge does not exist in the minimal graph")
            return
        high_or_mark = 3
        if distance <= 4:
            high_or_mark |= sum(1 << v for v in range(order) if degree[v] >= 4)
        saturated = sum(1 << v for v in range(order)
                        if v < 2 and degree[v] >= 2 or degree[v] >= 3 and row[v] & high_or_mark)
        candidates = ((1 << order) - 1) & ~(row[x] | (1 << x) | saturated)
        blocked, (short, medium, long) = forbidden_endpoints(row, x, candidates, order)
        if inspect is not None:
            inspect(row, order, x, candidates, blocked)
        allowed = row[x] | (candidates & ~blocked)
        exterior = 21 - order
        stats["paths3"] += (short & candidates).bit_count()
        stats["paths7"] += (medium & candidates & ~short).bit_count()
        stats["paths15"] += (long & candidates & ~short & ~medium).bit_count()

        def extend(v, child):
            if v == x or v > order:
                raise ValueError("invalid new edge")
            stats["edges_checked"] += 1
            check(max(order, v+1), add_edge(row, x, v), child, remaining-1, origin)

        if tag == 2:
            if allowed.bit_count() + exterior >= required:
                raise ValueError(f"claimed neighbor shortage is false at {origin}")
        elif tag == 3:
            if y >= order or (allowed & ~(1 << y)).bit_count() + exterior >= required:
                raise ValueError(f"claimed forced old edge is false at {origin}")
            extend(y, node.children[0])
        elif tag == 4:
            if allowed.bit_count() >= required:
                raise ValueError(f"claimed forced fresh edge is false at {origin}")
            extend(order, node.children[0])
        else:
            if tag not in (5, 6) or degree[x] + (exterior if tag == 5 else 0) >= required:
                raise ValueError(f"invalid exhaustive branching step at {origin}")
            mask = node.fields >> 5

            def child(v):
                if not mask & (1 << v):
                    raise ValueError(f"missing necessary extension at {origin}")
                return node.children[(mask & ((1 << v) - 1)).bit_count()]

            for v in members(allowed & ~row[x]):
                extend(v, child(v))
            if tag == 6 and order < 21:
                extend(order, child(order))

    for index, ((order, edges, pivot, seen, _), roots) in enumerate(zip(graph, addresses, strict=True)):
        row = neighbors_of(order, edges)
        for v, address in enumerate(roots):
            if address:
                if v == pivot or v in seen or v > order or v == order == 21:
                    raise ValueError("growth root is not an admissible extension")
                check(max(order, v+1), add_edge(row, pivot, v), address, fuel, (index, v))
                stats["starts"] += 1
    return stats


def inputs(worker, distance):
    name = (f"checker/near-reversals/distance-{distance}.json" if distance < 6
            else "checker/distance-six-reversed-copies.json")
    plan = json.loads((worker / name).read_bytes())
    raw = (worker / "corrected-packet" / plan["target"]).read_bytes()
    if hashlib.sha256(raw).hexdigest() != plan["sha256"]:
        raise ValueError("registered packed source differs")
    return raw.decode(), plan


def main(worker):
    expected = json.loads((worker / "checker/physical-growth-and-actions.json").read_bytes())
    for distance in range(2, 7):
        source, plan = inputs(worker, distance)
        stats = replay(distance, source, plan, packed_rows(source))
        if stats != expected[str(distance)]["growth"]:
            raise ValueError(f"growth replay differs for distance {distance}")
        print(json.dumps(stats), flush=True)


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
