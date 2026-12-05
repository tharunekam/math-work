"""Verify an explicit 304-edge Q7 class outside the 180 input classes."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import json
import sys

TARGET = ('dbff96696996bdffdbff69969669bdffdbff96696996bdff3ce7e7dbe7dbdb66'
          '62bdbd7ebd7e7ee1917e7ebd7ebdbd6278e7e7e7e7e7e798')


def main(path):
    words = json.loads(path.read_text())['canonical']
    edges = [(x,x ^ (1 << i)) for i in range(7) for x in range(128) if not x & (1 << i)]
    def decode_catalog(word):
        return {e for e,b in zip(edges,f'{int(word,16):0448b}') if b == '1'}
    # The displayed output uses bit zero for the first edge of this list.
    target = {e for j,e in enumerate(edges) if (int(TARGET,16) >> j) & 1}
    faces = []
    for i,j in combinations(range(7),2):
        a,b = 1 << i,1 << j
        for x in range(128):
            if not x & (a|b):
                faces.append({(x,x^a),(x,x^b),(x^a,x^a^b),(x^b,x^b^a)})
    assert len(edges) == 448 and len(faces) == 672
    histogram = Counter(len(target & face) for face in faces)
    assert len(target) == 304 and histogram == {1:48,2:96,3:528}
    listed = Counter()
    for w in words:
        graph = decode_catalog(w)
        assert len(graph) == 304
        counts = Counter(len(graph & face) for face in faces)
        assert not counts[0] and not counts[4]
        listed[counts[2]] += 1
    assert sum(listed.values()) == 180 and listed[96] == 0
    source = decode_catalog(words[0])
    boundary = {(u,v) for u,v in edges
                if ((0x8e >> (u & 7)) ^ (0x8e >> (v & 7))) & 1}
    assert len(boundary) == 96
    assert len(target ^ source) == 44 and not ((target ^ source) - boundary)
    print('First released source, three-axis truth table 0x8e on axes [0,1,2], offset 0.')
    print('Template edges 96, deleted 22, inserted 22, retained edges 304.')
    print('Target face-size histogram: 0=0 1=48 2=96 3=528 4=0.')
    print('Released classes by number of two-edge faces:', sorted(listed.items()))
    print('Target mask (first edge is bit zero):', TARGET)


if __name__ == '__main__':
    main(Path(sys.argv[1]))
