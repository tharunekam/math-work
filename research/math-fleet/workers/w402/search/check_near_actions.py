"""Verify every encoded ring, shortcut, marked-degree exclusion and row embedding."""
from pathlib import Path
import json
import sys

from check_growth_physical import add_edge, inputs, members, neighbors_of
from geodesic_surplus import packed_rows, variable
from pack_growth_bank import rows_of_addresses


def searched_path(board, start, last, vertices):
    def visit(u, remaining, used, reversed_path):
        if remaining == 0:
            return [start, *reversed_path] if board[u] & (1 << start) else None
        for w in members(board[u] & ~used & ~(1 << start)):
            result = visit(w, remaining - 1, used | (1 << w), [w, *reversed_path])
            if result is not None:
                return result
        return None
    return visit(last, vertices - 2, 1 << last, [last])


def is_cycle(board, path, order):
    return (path is not None and len(path) in (4, 8, 16) and len(set(path)) == len(path)
            and all(0 <= x < order and board[x] & (1 << path[(i+1) % len(path)]) for i, x in enumerate(path)))


def forced(board, grown, pivot, j, order):
    for x in (pivot, j):
        if x < 2 and grown[x].bit_count() >= 3:
            return "crowd", True
    for x in (pivot, j):
        if grown[x].bit_count() >= 4 and grown[x] & 3:
            return "saturated", True
    for u in members(board[pivot] & ~(1 << j)):
        for v in members(board[j] & ~(1 << pivot)):
            if board[u] & (1 << v):
                return "square", is_cycle(grown, [pivot, u, v, j], order)
    return None


def ranked_route(board, length, rank):
    walk = [0]
    for _ in range(max(0, length-2)):
        choices = [v for v in members(board[walk[-1]]) if v != 1 and v not in walk]
        if not choices:
            walk.append(0)
            rank = 0
        else:
            rank, index = divmod(rank, len(choices))
            walk.append(choices[index])
    return [*walk, 1]


def next_action(distance, index, order, pivot, j, bits, graph, board, grown):
    k = max(order, j+1)
    local = forced(board, grown, pivot, j, k)
    if local is not None:
        return local[0], local[1], None, bits
    if distance == 4:
        if board[j] and order >= 8:
            for size, label in [(8, "octagon"), (16, "hexadecagon")]:
                if size <= order:
                    path = searched_path(board, pivot, j, size)
                    if path is not None:
                        return label, is_cycle(grown, path, k), None, bits
        tag = 5 if bits % 2 == 0 else 1 if bits % 4 == 1 else 7
        bits >>= 1 if tag == 5 else 2
    elif bits % 2 == 0:
        path = searched_path(board, pivot, j, 8)
        return "octagon", is_cycle(grown, path, k), None, bits >> 1
    else:
        tag, bits = bits % 8, bits >> 3
        if tag == 3:
            path = searched_path(board, pivot, j, 16)
            return "hexadecagon", is_cycle(grown, path, k), None, bits
    if tag == 7:
        length = bits % 32
        rank, bits = variable(bits >> 5)
        path = ranked_route(grown, length, rank)
        valid = len(path)-1 < distance and all(grown[u] & (1 << v) for u, v in zip(path, path[1:]))
        return "route", valid, None, bits
    delta, bits = variable(bits)
    child = max(0, index - 1 - delta)
    if tag == 5:
        names = list(range(k))
        label = "previous"
    elif tag == 1:
        count, bits = bits % 32, bits >> 5
        changed, bits = bits % (1 << count), bits >> count
        names = []
        for original in range(count):
            if changed & (1 << original):
                names.append(bits % 32)
                bits >>= 5
            else:
                names.append(original)
        label = "copy"
    else:
        raise ValueError("unknown row-instruction tag")
    n, edges = graph[child][:2]
    valid = (child < index and len(names) == n and len(set(names)) == n and names[:2] == [0, 1]
             and all(0 <= v < k for v in names) and all(grown[names[u]] & (1 << names[v]) for u, v in edges))
    return label, valid, child, bits


def replay(distance, source, plan):
    graph = packed_rows(source, retain_payload=True)
    roots = rows_of_addresses(source, plan)
    live = {i for low, high in plan["live_ranges"] for i in range(low, high+1)}
    aliases = {w["row"] for w in plan["witnesses"]}
    stats = {"distance":distance, "rows":0, "actions":0,
             **dict.fromkeys(("guard", "crowd", "saturated", "square", "octagon", "hexadecagon",
                              "route", "previous", "copy"), 0)}
    for index in sorted(live - aliases):
        order, edges, pivot, seen, actions, bits = graph[index]
        if pivot >= order or len(seen) >= (2 if pivot < 2 else 3):
            raise ValueError("invalid pivot or missing-neighbor witness")
        stats["rows"] += 1
        board = neighbors_of(order, edges)
        for j in range(order + (order < 21)):
            if j == pivot or j in seen:
                continue
            grown = add_edge(board, pivot, j)
            label, valid, child, bits = next_action(distance, index, order, pivot, j, bits, graph, board, grown)
            if roots[index][j]:
                label = "guard"
            elif not valid:
                raise ValueError(f"physical {label} failed at distance {distance}, row {index}, neighbor {j}")
            elif child is not None and (child != actions[j] or child not in live):
                raise ValueError("referenced row differs from the reachable proof")
            stats[label] += 1
            stats["actions"] += 1
        if bits:
            raise ValueError("row payload was not consumed completely")
    if (stats["actions"], stats["rows"]) != (plan["remaining_extensions"], plan["ordinary_rows"]):
        raise ValueError("physical search has incomplete coverage")
    return stats


def main(worker):
    expected = json.loads((worker / "checker/physical-growth-and-actions.json").read_bytes())
    for distance in range(2, 7):
        source, plan = inputs(worker, distance)
        stats = replay(distance, source, plan)
        if stats != expected[str(distance)]["extensions"]:
            raise ValueError(f"action replay differs for distance {distance}")
        print(json.dumps(stats), flush=True)


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
