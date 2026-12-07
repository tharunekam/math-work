"""Directly verify the fourteen-point sharpness witness."""
import hashlib
import itertools
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def main():
    tokens = (ROOT / 'witness.txt').read_text().split()
    word = tokens[0]
    rows = list(map(int, tokens[1:]))
    order = 14
    triples = list(itertools.combinations(range(order), 3))
    assert len(word) == len(triples) and set(word) <= {'0', '1'}
    ordinary = {triple for triple, value in zip(triples, word) if value == '1'}
    assert len(ordinary) == 218 and len(rows) == order
    assert all(not (rows[i] >> j & rows[j] >> i & 1)
               for i, j in itertools.combinations(range(order), 2))
    assert all(0 <= row < (1 << order) and not row >> i & 1 for i, row in enumerate(rows))
    forks = {triple for triple in triples
             if any(all(rows[centre] >> other & 1 for other in triple if other != centre)
                    for centre in triple)}
    assert not ordinary & forks
    holes = set(triples) - ordinary - forks
    quadruples = list(itertools.combinations(range(order), 4))
    assert all(not all(triple in ordinary for triple in itertools.combinations(quadruple, 3))
               for quadruple in quadruples)
    arcs = sum(row.bit_count() for row in rows)
    assert arcs == 67 and len(holes) == 18
    addable = [triple for triple in triples if triple not in ordinary
               and all(not all(face in ordinary | {triple}
                               for face in itertools.combinations(quadruple, 3))
                       for quadruple in quadruples)]
    assert addable == [(0, 6, 10)]
    result = {'order': order, 'ordinary': len(ordinary), 'arcs': arcs,
              'blank_pairs': 91 - arcs, 'holes': len(holes), 'forks': len(forks),
              'checked_quadruples': len(quadruples), 'rows': rows,
              'hole_triples': sorted(holes), 'addable_ordinary_triples': addable,
              'source_sha256': hashlib.sha256((ROOT / 'witness.c').read_bytes()).hexdigest(),
              'witness_sha256': hashlib.sha256((ROOT / 'witness.txt').read_bytes()).hexdigest(),
              'exit': 0}
    print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
