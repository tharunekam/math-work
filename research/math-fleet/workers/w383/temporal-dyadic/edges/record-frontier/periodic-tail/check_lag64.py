"""Validate the lag-64 finite certificate by direct cyclic stepping, rank descent, and exact path counts."""
from pathlib import Path
import json
from fractions import Fraction

p = 64
full = (1 << p) - 1

def rotate_right(w, s):
    return ((w >> s) | (w << (p - s))) & full

def check():
    data = json.loads(Path(__file__).with_name("lag64-certificate.json").read_text())
    rows = data["rows"]
    histograms = []
    for idx, row in enumerate(rows):
        a, b = (int(v, 16) for v in row[:2])
        assert 0 <= a <= full and 0 <= b <= full
        bit, c = 0, 0
        for t in range(p):
            c |= bit << t
            bit ^= ((a | b) >> t) & 1
        if bit:
            assert len(row) == 4 and row[2:4] == [1, 1]
            histograms.append([1])
            continue
        assert len(row) == 8
        lo, hi, hs = [], [], []
        for k, child in enumerate((c, c ^ full)):
            ref, shift = row[4+2*k:6+2*k]
            assert 0 <= ref < idx and 0 <= shift < p
            dest = rows[ref]
            assert tuple(int(s, 16) for s in dest[:2]) == (rotate_right(b,shift), rotate_right(child,shift))
            lo.append(dest[2])
            hi.append(dest[3])
            hs.append(histograms[ref])
        assert row[2:4] == [1+min(lo),1+max(hi)]
        histograms.append([0] + [sum(v[j] for v in hs if j < len(v)) for j in range(max(map(len,hs)))])
    start = rows[data["start"]]
    alternating = sum(1 << t for t in range(1,p,2))
    assert tuple(int(s,16) for s in start[:2]) == (rotate_right(alternating,data["start_rotate_right"]),)*2
    hist = histograms[data["start"]]
    assert [str(v) for v in hist] == data["offset_histogram"]
    assert sum(Fraction(a,2**i) for i,a in enumerate(hist)) == 1
    assert sum((i+1)*Fraction(a,2**i) for i,a in enumerate(hist)) == Fraction(int(data["expect_numerator"]),int(data["expect_denominator"]))
    assert [i+1 for i,a in enumerate(hist) if a] == [n for n in range(10,105) if n != 100]
    return {"checked_rows":len(rows),"offsets":[10,104],"unique_internal_missing_offset":100}

if __name__ == "__main__":
    print(json.dumps(check(), sort_keys=True))
