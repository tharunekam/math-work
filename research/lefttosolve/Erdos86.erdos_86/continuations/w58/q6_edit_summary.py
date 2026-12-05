"""Check attained edit distances, then weight the marked inputs as labelled six-cubes."""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from pathlib import Path
import sys

from check_q5_dense_catalog import CubeActions


def edge_bit(x, i):
    site = (x & ((1 << i)-1)) | (x >> (i+1) << i)
    return 1 << (32*i+site)


def face_masks():
    return [edge_bit(x,i) | edge_bit(x^(1<<j),i) | edge_bit(x,j) | edge_bit(x^(1<<i),j)
            for i,j in combinations(range(6),2) for x in range(64)
            if x & ((1<<i) | (1<<j)) == 0]


def join(a, b, t):
    g = t << 160
    for i in range(5):
        g |= ((a >> (16*i)) & 65535) << (32*i)
        g |= ((b >> (16*i)) & 65535) << (32*i+16)
    return g


def summarize(facets, raw, results):
    if len(raw) != 5521 or len(results) != len(raw):
        raise ValueError("incomplete empty 131-edge catalogue")
    bottom = {int(mask,16): int(count) for size,mask,count in (r.split() for r in facets)}
    actions = CubeActions()
    identify = lru_cache(None)(actions.orbit)
    masks = face_masks()
    table = Counter()
    marked = Counter()
    examples = {}
    for row, out in zip(raw,results):
        a,b,t = (int(x,16) for x in row.split())
        source, delta, target = out.split()
        g, h, d = int(source,16), int(target,16), int(delta)
        assert g == join(a,b,t) and g.bit_count() == 131 and h.bit_count() == 132
        assert (g^h).bit_count() == d
        assert all(g&f != f and h&f not in (0,f) for f in masks)
        empty = sum(not (g&f) for f in masks)
        assert empty in (1,2)
        sizes = [((g>>(32*i)) & 0xffffffff).bit_count() for i in range(6)]
        assert sizes[5] == min(sizes)
        same = a.bit_count() == b.bit_count() and identify(a)[0] == identify(b)[0]
        weight = Fraction(6 * bottom[a] * (1 if same else 2), sizes.count(sizes[5]))
        table[empty,d] += weight
        marked[empty,d] += 1
        examples.setdefault((empty,d),(source,target))
    for e, expected in [(1,109278720),(2,2419200)]:
        assert sum(v for (k,d),v in table.items() if k==e) == expected
    assert table[1,1] == 93795840 and table[2,1] == 1658880
    print("empty_faces edit_distance marked_inputs labelled_graphs")
    for (e,d), n in sorted(table.items()):
        assert n.denominator == 1
        print(e,d,marked[e,d],n)
    worst = max(d for e,d in table)
    e,d = next(key for key in sorted(table) if key[1] == worst)
    source,target = examples[e,d]
    print("maximum",worst,"empty faces",e,"source",source,"nearest witness",target)


if __name__ == "__main__":
    if len(sys.argv)!=4:
        raise SystemExit("usage: python3 q6_edit_summary.py q5-catalog marked-131 edit-results")
    summarize(*(Path(f).read_text().splitlines() for f in sys.argv[1:]))
