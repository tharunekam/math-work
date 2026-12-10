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
