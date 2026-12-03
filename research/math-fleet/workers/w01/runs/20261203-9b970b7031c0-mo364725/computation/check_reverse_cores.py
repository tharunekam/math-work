"""Certify a two-tree in each saved terminal core by triangle-edge expansions."""
from itertools import combinations
from pathlib import Path
import hashlib
import json


def certify(path):
    data = json.loads(path.read_text())
    vertices = list(range(data['m']))
    tets = list(combinations(vertices, 4))
    core = [tets[i] for i in data['core']]
    removed = set(data['removed_triangles'])
    available = [s for k, s in enumerate(combinations(vertices, 3)) if k not in removed]
    assert {s for t in core for s in combinations(t, 3)} <= set(available)
    edges = set(combinations(vertices, 2))
    for v in vertices:
        seed = {e for e in edges if v in e}
        known = set(seed)
        expansion = []
        while True:
            old = len(known)
            for t in available:
                missing = set(combinations(t, 2)) - known
                if len(missing) == 1:
                    e = missing.pop()
                    known.add(e)
                    expansion.append((t, e))
            if old == len(known):
                break
        if known == edges:
            assert len(expansion) == len(edges) - len(seed)
            result = {'source': path.name, 'source_sha256': hashlib.sha256(path.read_bytes()).hexdigest(),
                      'fan_vertex': v, 'core_size': len(core), 'triangle_count': len(available),
                      'triangle_edge_pairs': expansion}
            target = path.with_name(path.name.replace('unresolved', 'certificate'))
            target.write_text(json.dumps(result, separators=(',', ':')) + '\n')
            print(path.name, 'certified', len(expansion), 'triangle and edge pairs', 'fan', v,
                  'core tetrahedra', len(core), 'available triangles', len(available),
                  'certificate', hashlib.sha256(target.read_bytes()).hexdigest())
            return
    print(path.name, 'no star closure')


if __name__ == '__main__':
    for path in sorted(Path(__file__).parent.glob('reverse-unresolved*.json')):
        certify(path)
