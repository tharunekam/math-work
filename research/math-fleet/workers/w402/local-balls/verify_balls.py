"""Prove local ball size lower bounds by enumerating full neighborhoods of interior labels."""
from itertools import combinations
from collections import deque
import hashlib
import json

def bit_indices(word):
    while word:
        low = word & -word
        yield low.bit_length() - 1
        word ^= low

def add(graph, x, y):
    rows = list(graph)
    if y == len(rows):
        rows.append(0)
    assert x != y and not (rows[x] & (1 << y))
    rows[x] |= 1 << y
    rows[y] |= 1 << x
    return tuple(rows)

def distances(graph):
    levels = [None] * len(graph)
    levels[0] = 0
    todo = deque([0])
    while todo:
        x = todo.popleft()
        for y in bit_indices(graph[x]):
            if levels[y] is None:
                levels[y] = levels[x] + 1
                todo.append(y)
    assert None not in levels
    return levels

def closes_cycle(graph, start, end):
    def walk(x, used, depth):
        if x == end and depth:
            return depth in (3, 7)
        if depth == 7:
            return False
        return any(walk(y, used | (1 << y), depth+1)
                   for y in bit_indices(graph[x] & ~used))
    return walk(start, 1 << start, 0)

def enumerate_ball(cap, radius, triangle):
    # The root has two distinct neighbors. Their adjacency fixes the initial case.
    root = (6, 1, 1)
    if triangle:
        root = add(root, 1, 2)
    explored = 0
    digest = hashlib.sha256()
    def visit(graph):
        nonlocal explored
        explored += 1
        digest.update(b" ".join(str(r).encode() for r in graph) + b"\n")
        depth = distances(graph)
        degrees = [row.bit_count() for row in graph]
        high = sum(1 << v for v,d in enumerate(degrees) if d >= 4)
        if any(graph[v] & (1 | high) for v in bit_indices(high)):
            return None
        actions = []
        for x,d in enumerate(degrees):
            if depth[x] >= radius or d >= (2 if x == 0 else 3):
                continue
            options = []
            for y in range(len(graph)):
                if x == y or graph[x] & (1 << y):
                    continue
                if y == 0 and degrees[0] >= 2:
                    continue
                if degrees[y] >= 3 and graph[y] & (1 | high):
                    continue
                if not triangle and {x,y} == {1,2}:
                    continue
                if not closes_cycle(graph, x, y):
                    options.append(y)
            needed = (2 if x == 0 else 3) - d
            if len(options) + cap - len(graph) < needed:
                return None
            actions.append((len(options),x,needed,options))
        if not actions:
            return graph
        _,pivot,needed,options = min(actions, key=lambda a:(a[0],a[1]))
        # Enumerate old-neighbor counts and then combinations. This visits the
        # same children as the independent binary recursion in a different order.
        for k in range(max(0,needed - cap + len(graph)), min(needed,len(options)) + 1):
            for old in combinations(options,k):
                grown = graph
                for y in old:
                    if closes_cycle(grown,pivot,y):
                        break
                    grown = add(grown,pivot,y)
                else:
                    for _ in range(needed-k):
                        grown = add(grown,pivot,len(grown))
                    example = visit(grown)
                    if example is not None:
                        return example
        return None
    example = visit(root)
    return dict(cap=cap, radius=radius, triangle=triangle, visited=explored,
                exhausted=example is None, example=example, traversal_sha256=digest.hexdigest())

if __name__ == "__main__":
    for radius,triangle,minimum in [(3,True,8),(3,False,9),(4,True,11),(4,False,12),
                                    (5,True,15),(5,False,16),(6,True,19),(6,False,19)]:
        for cap in (minimum-1,minimum):
            print(json.dumps(enumerate_ball(cap,radius,triangle)),flush=True)
