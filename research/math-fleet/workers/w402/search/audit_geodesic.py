"""Independently validate every transition of a geodesic search certificate."""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path


def inspect_certificate(data):
    bound, distance = data["bound"], data.get("distance")
    longest = data.get("longest")
    rows = data["rows"]
    counts = Counter()
    metadata = getattr(rows, "metadata", lambda i: rows[i][:2])

    def edge(a, b):
        return min(a, b), max(a, b)

    def check_action(action, order, edges, limit):
        if isinstance(action, list):
            assert len(action) in (4, 8, 16) and len(set(action)) == len(action)
            assert all(0 <= u < order for u in action)
            assert all(edge(u, v) in edges for u, v in zip(action, action[1:] + action[:1]))
            counts[f"cycle_{len(action)}"] += 1
            return
        if isinstance(action, dict) and "adjacent_marks" in action:
            assert longest is not None and edge(0, 1) in edges
            counts["adjacent_marks"] += 1
            return
        if isinstance(action, dict) and "advance" in action:
            ring = action["advance"]
            size = len(ring)
            assert longest is not None and size > longest and size not in (4, 8, 16)
            assert len(set(ring)) == size and 0 in ring and 1 in ring
            assert all(0 <= v < order for v in ring)
            assert all(edge(u, v) in edges for u, v in zip(ring, ring[1:] + ring[:1]))
            x, y = ring.index(0), ring.index(1)
            clockwise = (y - x) % size
            arc = min(clockwise, size - clockwise)
            assert arc >= 2
            step = 1 if arc == clockwise else -1
            sequence = [ring[(x + step * i) % size] for i in range(size)]
            labels = [0, 1, *[v for v in sequence if v not in (0, 1)]]
            names = [0 if i == 0 else 1 if i == arc else i + 1 if i < arc else i for i in range(size)]
            assert all(edge(labels[i], labels[j]) in edges for i, j in zip(names, names[1:] + names[:1]))
            counts["longer_marked_ring"] += 1
            return
        if isinstance(action, dict) and "route" in action:
            route = action["route"]
            assert route[0] == 0 and route[-1] == 1 and len(route) - 1 < distance
            assert all(0 <= u < order for u in route)
            assert all(edge(u, v) in edges for u, v in zip(route, route[1:]))
            counts["shorter_walk"] += 1
            return
        if isinstance(action, dict) and "full_neighbor" in action:
            mark, center, *neighbors = action["full_neighbor"]
            assert data.get("near_cubic") and mark in (0, 1) and 0 <= center < order
            assert len(neighbors) == 4 and neighbors == sorted(set(neighbors))
            assert edge(mark, center) in edges
            assert all(0 <= v < order and edge(center, v) in edges for v in neighbors)
            counts["full_neighbor"] += 1
            return
        if isinstance(action, dict) and "crowd" in action:
            mark, *neighbors = action["crowd"]
            assert data["exact_two"] and mark in (0, 1) and len(neighbors) == len(set(neighbors)) == 3
            assert all(0 <= v < order and edge(mark, v) in edges for v in neighbors)
            counts["degree_overflow"] += 1
            return
        child = action if isinstance(action, int) else action["row"]
        assert 0 <= child < limit
        child_order, child_edges = metadata(child)
        if isinstance(action, int):
            labels = list(range(child_order))
            assert child_order == order
            counts["identity"] += 1
        else:
            labels = action["labels"]
            counts["embedding"] += 1
        assert len(labels) == len(set(labels)) == child_order and labels[:2] == [0, 1]
        assert all(0 <= v < order for v in labels)
        assert all(edge(labels[u], labels[v]) in edges for u, v in child_edges)

    for row_number, (order, links, pivot, seen, actions) in enumerate(rows):
        assert 2 <= order <= bound and 0 <= pivot < order
        assert len(seen) < (2 if pivot < 2 else 3) and len(seen) == len(set(seen))
        assert all(0 <= u < order and u != pivot for u in seen)
        edges = {edge(u, v) for u, v in links}
        assert len(edges) == len(links) and all(0 <= u < v < order for u, v in edges)
        assert len(actions) == order + (order < bound)
        for j, action in enumerate(actions):
            if j == pivot or j in seen:
                assert action is None
            else:
                check_action(action, order + (j == order), edges | {edge(pivot, j)}, row_number)
    if longest is None:
        start = [0, *range(2, distance + 1), 1]
        initial = {edge(u, v) for u, v in zip(start, start[1:])}
        size = distance + 1
        scope = {"distance": distance}
        if "ear_mask" in data:
            mask = data["ear_mask"]
            assert isinstance(mask,int) and 0 <= mask < 1 << distance and mask & (mask << 1) == 0
            # Reconstruct names from the matching's blocks. Distinct blocks
            # give distinct off-path vertices, in their first occurrence order.
            groups = []
            for i,node in enumerate(start):
                if i and mask & (1 << (i-1)):
                    groups[-1].append(node)
                else:
                    groups.append([node])
            for k,group in enumerate(groups):
                for node in group:
                    initial.add(edge(node,size+k))
            size += len(groups)
            scope["ear_mask"] = mask
    else:
        arc = data["arc"]
        assert (longest == arc == 0) or (2 <= arc <= longest // 2 and longest not in (4, 8, 16))
        start = [0 if i == 0 else 1 if i == arc else i + 1 if i < arc else i for i in range(longest)]
        initial = {edge(u, v) for u, v in zip(start, start[1:] + start[:1])}
        size = longest or 2
        scope = {"longest": longest, "arc": arc}
    check_action(data["root"], size, initial, len(rows))
    return {"bound": bound, **scope, "rows": len(rows),
            "exact_two": data["exact_two"], "witnesses": dict(sorted(counts.items()))}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path)
    args = parser.parse_args()
    raw = args.certificate.read_bytes()
    print(json.dumps({**inspect_certificate(json.loads(raw)), "sha256": hashlib.sha256(raw).hexdigest()}))
