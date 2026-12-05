"""Generate and verify the order-ten partial Steiner triple extension witnesses.

Run with Python 3.10+ and pynauty==2.8.8.1, e.g.
  PYTHONPATH=lean-env/n10-python python session/n10/generate_transitions.py \
    lean-env/n10-partial-steiner-representatives.json session/n10/transitions.json

The input triples are zero-based point lists. Each representative lists indices
into that triple array. Row i of the output is a list of [added triple mask,
target representative index, packed permutation]. Digit i, in base 16 and
counting from the least significant digit, gives the image of point i.
"""

import argparse
import hashlib
import json
from itertools import combinations
from pathlib import Path

import pynauty


POINT_COUNT = 10


def incidence_graph(triples):
    """Keep all ten point vertices, including isolated ones, in a color class."""
    size = POINT_COUNT + len(triples)
    adjacency = {v: [] for v in range(size)}
    for index, triple in enumerate(triples, start=POINT_COUNT):
        adjacency[index] = list(triple)
        for point in triple:
            adjacency[point].append(index)
    return pynauty.Graph(size, directed=False, adjacency_dict=adjacency,
                         vertex_coloring=[set(range(POINT_COUNT)),
                                          set(range(POINT_COUNT, size))])


def triple_mask(triple):
    return sum(1 << point for point in triple)


def generate(input_data):
    if input_data['n'] != POINT_COUNT:
        raise ValueError('Expected ten points')
    triples = [tuple(triple) for triple in input_data['triples']]
    representatives = [[triples[t] for t in row] for row in input_data['representatives']]
    index = {}
    for row_index, system in enumerate(representatives):
        graph = incidence_graph(system)
        key = (len(system), pynauty.certificate(graph))
        if key in index:
            raise ValueError(f'Duplicate representative at row {row_index}')
        index[key] = row_index, pynauty.canon_label(graph)
    candidates = sorted(triples, key=triple_mask)
    result = []
    for system in representatives:
        forbidden = {pair for t in system for pair in combinations(t, 2)}
        row = []
        for triple in candidates:
            if any(pair in forbidden for pair in combinations(triple, 2)):
                continue
            graph = incidence_graph([*system, triple])
            target, target_labels = index[(len(system) + 1, pynauty.certificate(graph))]
            source_labels = pynauty.canon_label(graph)
            # The ith entries name the vertices at the same canonical position.
            images = dict(zip(source_labels, target_labels, strict=True))
            packed = sum(images[p] << (4 * p) for p in range(POINT_COUNT))
            row.append([triple_mask(triple), target, packed])
        result.append(row)
    return result


def verify(input_data, transitions):
    """Check the serialized witness with plain arithmetic, independently of nauty."""
    triples = [triple_mask(t) for t in input_data['triples']]
    all_triples = [m for m in range(1 << POINT_COUNT) if m.bit_count() == 3]
    assert sorted(triples) == all_triples
    systems = [{triples[t] for t in row} for row in input_data['representatives']]
    assert systems[0] == set() and len(systems) == len(transitions) == 1681
    for source, row in zip(systems, transitions, strict=True):
        expected = [m for m in all_triples if all((m & t).bit_count() < 2 for t in source)]
        assert [entry[0] for entry in row] == expected
        for added, target, packed in row:
            assert 0 <= target < len(systems) and 0 <= packed < (1 << (4 * POINT_COUNT))
            permutation = [(packed >> (4 * i)) & 15 for i in range(POINT_COUNT)]
            assert sorted(permutation) == list(range(POINT_COUNT))
            image = {sum(1 << permutation[i] for i in range(POINT_COUNT) if mask & (1 << i))
                     for mask in source | {added}}
            assert image == systems[target]
    assert sum(map(len, transitions)) == 17702


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('representatives', type=Path)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    input_data = json.loads(args.representatives.read_bytes())
    transitions = generate(input_data)
    payload = (json.dumps(transitions, separators=(',', ':')) + '\n').encode()
    verify(input_data, json.loads(payload))
    args.output.write_bytes(payload)
    print(f'{len(transitions)} representatives; {sum(map(len, transitions))} transitions')
    print(f'{hashlib.sha256(payload).hexdigest()}  {args.output}')


if __name__ == '__main__':
    main()
