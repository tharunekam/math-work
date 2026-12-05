"""Verify exact multiplicity histogram counts and extrema in bounded-memory input blocks."""
from collections import Counter
from math import isqrt
from pathlib import Path
import sys
import numpy as np


def verify(path):
    rows = Path(path).read_text().splitlines()
    high = int(rows[0].split()[1])
    odds = np.ones(high//2 + 1, dtype=np.bool_)
    odds[0] = False
    for q in range(3, isqrt(high)+1, 2):
        if odds[q//2]:
            odds[q*q//2::q] = False
    f = [0, 1]
    while f[-1] <= high:
        f.append(f[-1] + f[-2])
    d = Counter(a+b*b for a in f[2:] for b in f[2:] if (a%2 or b%2) and a+b*b <= high)
    output = []
    for parity in (1, 0):
        first = 5 if parity else 6
        offsets = {v:k for v,k in d.items() if v%2 != parity}
        assert sum(offsets.values()) < 65536
        buckets = [{},{}]
        sums = [0,0]
        for lo in range(first,high+1,2*(1<<17)):
            length = min(1<<17,(high-lo)//2+1)
            counts = np.zeros((2,length), dtype=np.uint16)
            for shift,w in offsets.items():
                # For n=lo+2i and residual=2j+1, j=initial+i.
                initial = (lo-shift-1)//2
                start = max(0,-initial)
                if start >= length:
                    continue
                marker = odds[initial+start:initial+length]
                counts[0,start:] += marker
                for _ in range(w):
                    counts[1,start:] += marker
            for ordered,seq in enumerate(counts):
                sums[ordered] += int(seq.sum())
                hist = np.bincount(seq)
                for k in np.flatnonzero(hist):
                    mask = seq == k
                    i = int(mask.argmax())
                    j = length-1-int(mask[::-1].argmax())
                    b = buckets[ordered].setdefault(k,[0,lo+2*i,0])
                    b[0] += int(hist[k])
                    b[2] = lo+2*j
        for ordered in (0,1):
            mass = sum(offsets.values()) if ordered else len(offsets)
            output.append(f"CENSUS {high} {parity} {ordered} {mass} {sums[ordered]}")
            output.extend(f"{k} {n} {lo} {hi}" for k,(n,lo,hi) in sorted(buckets[ordered].items()))
    assert rows == output
    print(f"All counts, sums and extrema for both conventions and parities agree through {high}.",flush=True)


if __name__ == "__main__":
    for path in sys.argv[1:]:
        verify(path)
