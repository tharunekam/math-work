"""Search finite strip subsets for cycles with a determined masked output at every step."""

from collections import deque
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "channels"))
from search import graph
from make_masks import tables, mask


def shortest(edges, starts, target):
    queue = deque(starts)
    parent = {x: None for x in starts}
    while queue:
        state = queue.popleft()
        if state == target:
            word = []
            while parent[state] is not None:
                state, bit = parent[state]
                word.append(str(bit))
            return ''.join(word[::-1])
        for bit, nxt in edges[state].items():
            if nxt not in parent:
                parent[nxt] = state, bit
                queue.append(nxt)
    return None


def accessible(start, img, odd):
    edges = {}
    seen = {start}
    queue = deque([start])
    while queue:
        x = queue.popleft()
        edges[x] = {}
        for wall in (0, 1):
            if wall == 0 and x & odd and x & ~odd:
                continue
            y = img(x, wall)
            edges[x][wall] = y
            if y not in seen:
                seen.add(y)
                queue.append(y)
    return edges


def components(edges):
    reverse = {x: [] for x in edges}
    for x, choices in edges.items():
        for y in choices.values():
            reverse[y].append(x)
    ordered = []
    seen = set()
    for root in edges:
        if root in seen:
            continue
        seen.add(root)
        stack = [(root, iter(edges[root].values()))]
        while stack:
            x, rest = stack[-1]
            y = next(rest, None)
            if y is None:
                ordered.append(x)
                stack.pop()
            elif y not in seen:
                seen.add(y)
                stack.append((y, iter(edges[y].values())))
    seen.clear()
    for root in reversed(ordered):
        if root not in seen:
            group = {root}
            stack = [root]
            seen.add(root)
            while stack:
                for y in reverse[stack.pop()]:
                    if y not in seen:
                        stack.append(y)
                        seen.add(y)
                        group.add(y)
            yield group


if __name__ == '__main__':
    img, full, odd = graph(6)
    base = mask(tables()[-1][0][0])
    edges = accessible(base, img, odd)
    print('reachable',len(edges), 'base',hex(base))
    for c in sorted(components(edges),key=len,reverse=True)[:8]:
        inside={x:{b:y for b,y in edges[x].items() if y in c} for x in c}
        print('scc',len(c),sum(map(len,inside.values())),base in c)
        loops=[]
        for x,choices in inside.items():
            if len(choices)==2:
                out=[str(b)+shortest(inside,[y],x) for b,y in choices.items()]
                loops.append((max(map(len,out)),len(out[0])+len(out[1]),hex(x),out))
        if loops:
            print('shortest pairs', sorted(loops)[:5])
