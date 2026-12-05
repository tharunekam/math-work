"""Replace an embedded subgraph by a closed cycle when its old edges already imply it."""
from collections import Counter


def vertices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def closing_cycle(neighbors, start, end, length):
    """Mirror the bounded simple-path search in RanklessLocal.findClosingPath."""
    if len(neighbors) - 1 < length or not neighbors[end]:
        return None
    reach = [1 << end]
    for _ in range(length - 1):
        previous = reach[-1]
        usable = sum(1 << u for u, adjacent in enumerate(neighbors)
                     if u != end and adjacent & previous)
        reach.append(usable)
    if not reach[length - 1] & (1 << start):
        return None
    path = [start]

    def extend(u, remaining, used):
        if remaining == 0:
            return bool(neighbors[u] & (1 << end))
        options = neighbors[u] & reach[remaining] & ~used
        for v in vertices(options):
            path.append(v)
            if extend(v, remaining - 1, used | (1 << v)):
                return True
            path.pop()
        return False

    return [*path, end] if extend(start, length - 2, 1 << start) else None


def shorter_route(neighbors, pivot, other, distance):
    previous = {0: None}
    frontier = [0]
    for _ in range(1, distance):
        following = []
        for u in frontier:
            mask = neighbors[u]
            if u == pivot:
                mask |= 1 << other
            if u == other:
                mask |= 1 << pivot
            for v in vertices(mask):
                if v in previous:
                    continue
                previous[v] = u
                if v == 1:
                    route = [1]
                    while route[-1] != 0:
                        route.append(previous[route[-1]])
                    return list(reversed(route))
                following.append(v)
        frontier = following
    return None


def close_reference(neighbors, pivot, other, distance):
    nu = sorted(vertices(neighbors[pivot] | (1 << other)))
    nv = sorted(vertices(neighbors[other] | (1 << pivot)))
    for center, ns in ((pivot, nu), (other, nv)):
        if center < 2 and len(ns) >= 3:
            return "crowd", {"crowd": [center, *ns[:3]]}
    for center, ns in ((pivot, nu), (other, nv)):
        if len(ns) >= 4 and ns[0] < 2:
            return "full_neighbor", {"full_neighbor": [ns[0], center, *ns[:4]]}
    for u in vertices(neighbors[pivot] & ~(1 << other)):
        common = neighbors[u] & neighbors[other] & ~(1 << pivot)
        if common:
            v = next(vertices(common))
            return "cycle4", [pivot, u, v, other]
    if distance > 2:
        route = shorter_route(neighbors, pivot, other, distance)
        if route is not None:
            return "shorter_walk", {"route": route}
    for length in (8, 16):
        cycle = closing_cycle(neighbors, pivot, other, length)
        if cycle is not None:
            return f"cycle{length}", cycle
    return None


def replace_references(data):
    original = data["rows"]
    root = data["root"] if isinstance(data["root"], int) else data["root"]["row"]
    live = {root}
    retained = {}
    replaced = Counter()
    count = 0
    for i in reversed(range(root + 1)):
        if i not in live:
            continue
        n, edges, pivot, seen, actions = original[i]
        neighbors = [0] * (n + 1)
        for u, v in edges:
            neighbors[u] |= 1 << v
            neighbors[v] |= 1 << u
        rewritten = list(actions)
        for j, action in enumerate(actions):
            if not isinstance(action, int) and not (isinstance(action, dict) and "row" in action):
                continue
            count += 1
            local = close_reference(neighbors, pivot, j, data["distance"])
            if local is None:
                live.add(action if isinstance(action, int) else action["row"])
            else:
                kind, rewritten[j] = local
                replaced[kind] += 1
        retained[i] = [n, edges, pivot, seen, rewritten]
    mapping = {old: new for new, old in enumerate(sorted(live))}

    def translate(action):
        if isinstance(action, int):
            return mapping[action]
        if isinstance(action, dict) and "row" in action:
            return {**action, "row": mapping[action["row"]]}
        return action

    rows = [[n, edges, pivot, seen, list(map(translate, actions))]
            for _, (n, edges, pivot, seen, actions) in sorted(retained.items())]
    return {**data, "root": translate(data["root"]), "rows": rows}, {
        "original_rows": len(original), "active_rows": len(rows),
        "old_references": count, "replaced": dict(sorted(replaced.items())),
    }
