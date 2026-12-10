"""Check row and column orientations against the independent search input."""
import re
from pathlib import Path

here = Path(__file__).resolve().parent
matrix = here.parents[3] / "lemmas/ClassifierTwinsMatrix.lean"
starts = here.parent / "replay/TwinStarts.lean"
masks = [int(v, 16) for v in re.findall(r"0x([0-9a-f]+)", matrix.read_text())]
graphs = [tuple(int(v, 16) for v in pair) for pair in
          re.findall(r"\(0x([0-9a-f]+),0x([0-9a-f]+)\)", starts.read_text())]
assert len(masks) == len(graphs) == 174
for k, (m, (points, lines)) in enumerate(zip(masks, graphs)):
    begin = int(k >= 44)
    w = 0
    for i in range(begin, 6):
        for j in range(begin, 6):
            for x in [10+2*i, 11+2*i]:
                for y in [10+2*j, 11+2*j]:
                    bit = lines >> (35*x+y) & 1
                    assert bit == (points >> (35*y+x) & 1)
                    w |= bit << (6*i+j)
    assert m == w, (k, hex(m), hex(w))
print(f"All {len(masks)} ordered parent masks match the concrete two-tree labels.")

def layout(short, m):
    out = [0, 0]
    def add(s, x, y):
        out[s] |= 1 << (35*x + y)
        out[1-s] |= 1 << (35*y + x)
    def leaf(i):
        return 4 if short and not i else 10+i
    def edge(i,j):
        return (m >> (6*i + j)) & 1
    used = [set(), set()]
    for s in (0,1):
        for i in range(3): add(s,0,1+i)
        for i in range(6): add(1-s,1+i//2,4+i)
        for i in range(12): add(s,4+i//2,leaf(i))
    for i in range(6):
        for j in range(6):
            if not edge(i,j):
                continue
            u = 2*i + int(any(edge(i,jj) for jj in range(j)))
            v = 2*j + int(any(edge(ii,j) for ii in range(i)))
            assert u not in used[0] and v not in used[1]
            add(0,leaf(v),leaf(u))
            used[0].add(u)
            used[1].add(v)
    for s in (0,1):
        prefix = 0
        for i in range(int(short),12):
            for _ in range(1 if i in used[s] else 2):
                assert prefix <= 13
                add(s,10 if prefix==13 else 22+prefix,leaf(i))
                prefix += 1
    return tuple(out)

for k, (m, g) in enumerate(zip(masks, graphs)):
    assert layout(k >= 44, m) == g, k
print("All 174 complete packed layouts match both 1,225-bit components.")
