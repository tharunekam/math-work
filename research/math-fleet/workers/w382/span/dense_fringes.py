"""Enumerate dense outer intervals and test their pairs against the original 4-APs."""
import json
import sys

def suffix_caps(width):
    values = [0] * 18
    for mask in range(1 << 17):
        if all(not (mask & (mask >> d) & (mask >> (2*d)) & (mask >> (3*d))) for d in range(1, 6)):
            w = mask.bit_length()
            values[w] = max(values[w], mask.bit_count())
    for w in range(1, 18):
        values[w] = max(values[w], values[w-1])
    for w in range(18, width+1):
        values.append(min(values[t] + values[w-t] for t in range(1, 18)))
    return values

def dense(width, threshold=19):
    """Visit every admissible branch that can still reach threshold."""
    triples = [tuple(sum(1 << (i - j*d) for j in (1, 2, 3)) for d in range(1, i//3 + 1))
               for i in range(width)]
    caps = suffix_caps(width)
    found = []
    nodes = 0
    def visit(i, mask, size):
        nonlocal nodes
        nodes += 1
        if size + caps[width - i] < threshold:
            return
        if i == width:
            found.append(mask)
            return
        if all(mask & t != t for t in triples[i]):
            visit(i + 1, mask | (1 << i), size + 1)
        visit(i + 1, mask, size)
    visit(0, 0, 0)
    return found, nodes

def obstruction(width, mask):
    for d in range(1, (width - 1)//3 + 1):
        starts = mask & (mask >> d) & (mask >> (2*d)) & (mask >> (3*d))
        if starts:
            return (starts & -starts).bit_length() - 1, d
    return None

def verify(width):
    profiles, visited = dense(width)
    by_size = {}
    for m in profiles:
        assert m < 1 << width and not obstruction(width, m)
        by_size[m.bit_count()] = by_size.get(m.bit_count(), 0) + 1
    rows = 0
    for left in profiles:
        for right in profiles:
            union = left | (right << 45)
            witness = obstruction(45 + width, union)
            if witness is None:
                raise ValueError(f"compatible fringes at width {width}: {left} and {right}")
            a, d = witness
            assert d > 0 and a + 3*d < 45 + width
            assert all(union & (1 << (a + t*d)) for t in range(4))
            rows += 1
    return dict(span=45+width, fringe=width, threshold=19, visited=visited,
                by_size=by_size, incompatible_ordered_pairs=rows)

if __name__ == "__main__":
    print(json.dumps([verify(int(x)) for x in sys.argv[1:]], indent=2))
