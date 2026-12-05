"""Verify all spectral inequalities using only the Python standard library."""
from pathlib import Path
from check_bounds import trimmed_graph
import json


def components(rows):
    """Kosaraju with iterative depth-first postorder and reverse flood fill."""
    incoming = [[] for _ in rows]
    for p, row in enumerate(rows):
        for q in row:
            incoming[q].append(p)
    done = set(); post = []
    for i in range(len(rows)):
        if i in done:
            continue
        stack = [(i, False)]
        while stack:
            s, closing = stack.pop()
            if closing:
                post.append(s)
            elif s not in done:
                done.add(s); stack.append((s, True))
                stack.extend((t, False) for t in rows[s])
    unused = set(range(len(rows)))
    for s in reversed(post):
        if s not in unused:
            continue
        todo = [s]; unused.remove(s); part = []
        while todo:
            t = todo.pop(); part.append(t)
            for v in incoming[t]:
                if v in unused:
                    unused.remove(v); todo.append(v)
        yield sorted(part)


def verify(graph, witnesses, scale):
    branching = []
    for part in components(graph):
        members = set(part)
        if any(sum(t in members for t in graph[s]) > 1 for s in part):
            branching.append(part)
    assert sorted(branching) == sorted(c['vertices'] for c in witnesses)
    for c in witnesses:
        vertices = c['vertices']; index = {s:i for i,s in enumerate(vertices)}
        lo, hi = c['lower'], c['upper']
        assert scale <= lo < hi == lo+1
        assert len(c['lower_weight']) == len(c['upper_weight']) == len(vertices)
        for i, s in enumerate(vertices):
            indices = [index[t] for t in graph[s] if t in index]
            v, w = c['lower_weight'], c['upper_weight']
            assert v[i]>0 and w[i]>0
            assert scale*sum(v[t] for t in indices) > lo*v[i]
            assert scale*sum(w[t] for t in indices) < hi*w[i]


def main():
    data = json.loads(Path(__file__).with_name('spectral.json').read_text())
    for name, witnesses in data['component_bounds'].items():
        u, v = map(int, name.split('/'))
        verify(trimmed_graph(u, v), witnesses, data['denominator'])
    print('All nine spectral brackets verified by exact integer comparisons and independent component decomposition.')

if __name__ == '__main__':
    main()
