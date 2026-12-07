"""Verify a pair of integral scan schedules for a fixed oblong orientation."""
import argparse
from itertools import combinations
import json
from pathlib import Path

def verify(data):
    labels=data["labels"]
    side=data["side"]
    n=len(labels)
    orientation=int(data["wide_mask"],16)
    assert len(set(labels))==n and all(k>0 for k in labels)
    assert side>0 and 0<=orientation<1<<n
    widths=[k+((orientation>>i)&1) for i,k in enumerate(labels)]
    heights=[2*k+1-w for k,w in zip(labels,widths)]
    assert sum(w*h for w,h in zip(widths,heights))==side*side
    for spans,counts,name in ((widths,heights,"horizontal"),(heights,widths,"vertical")):
        patterns=data[name]
        assert len({m for m,c in patterns})==len(patterns)
        assert all(type(m) is int and 0<m<1<<n and type(c) is int and c>0 for m,c in patterns)
        assert sum(c for m,c in patterns)==side
        for m,_ in patterns:
            assert sum(span for i,span in enumerate(spans) if m>>i&1)==side
        for i,required in enumerate(counts):
            assert sum(c for m,c in patterns if m>>i&1)==required
    def together(name,i,j):
        return any(((mask>>i)&(mask>>j)&1) for mask,_ in data[name])
    return [(labels[i],labels[j]) for i,j in combinations(range(n),2)
            if together("horizontal",i,j) and together("vertical",i,j)]

if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("certificate",type=Path)
    d=json.loads(p.parse_args().certificate.read_text())
    conflicts=verify(d)
    assert len(conflicts)==d["conflicting_pairs"]
    assert tuple(d["conflicting_pair_example"]) in conflicts
    print(f"Both {d['side']}-scan schedules are exact; {len(conflicts)} tile pairs share both axes.")
