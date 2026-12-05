"""Independent deleted-vertex matching certificates for all 1,260 Q7 axis optima."""
from itertools import combinations
import json
from pathlib import Path
import sys


def matching_at_least(adj, left, removed, target):
    matched = {}
    def augment(u, seen):
        for v in adj[u]:
            if v == removed or v in seen:
                continue
            seen.add(v)
            if v not in matched or augment(matched[v], seen):
                matched[v] = u
                return True
        return False
    for u in left:
        if u != removed:
            augment(u, set())
        if len(matched) == target:
            return True
    return False


def audit(path):
    edges = [(x,x ^ (1 << j)) for j in range(7) for x in range(128) if not x & (1 << j)]
    raw = json.loads(path.read_text())['canonical']
    certificates = axes = 0
    for word in raw:
        bits = f'{int(word,16):0448b}'
        graph = {e for e,b in zip(edges,bits) if b == '1'}
        assert len(graph) == 304
        for d in range(7):
            flip = 1 << d
            sites = [x for x in range(128) if not x & flip]
            active = {x for x in sites if (x,x ^ flip) in graph}
            adj = {x:[] for x in sites}
            for u,v in graph:
                if u & flip or v & flip or (u ^ flip,v ^ flip) not in graph:
                    continue
                adj[u].append(v);adj[v].append(u)
                assert not (u in active and v in active)
            left = [x for x in sites if x.bit_count() % 2 == 0]
            for removed in active:
                assert matching_at_least(adj,left,removed,64-len(active))
                certificates += 1
            axes += 1
    print(f'{len(raw)} input masks, {axes} marked axes, {certificates} '
          'occupied-site deletions with matching certificates')
    print('After deleting any occupied site, every independent set has '
          'size at most the original rung count minus one.')


if __name__ == '__main__':
    audit(Path(sys.argv[1]))
