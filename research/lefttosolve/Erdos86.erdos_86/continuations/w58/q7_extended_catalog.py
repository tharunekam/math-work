"""Combine the released seeds and the new classes reached by one local move."""
from itertools import combinations
from pathlib import Path
import argparse
import gzip
import json

from q7_axis_closure import canonical


def keys(path):
    data = gzip.decompress(path.read_bytes()) if path.suffix == ".gz" else path.read_bytes()
    return {int(word,16) for word in data.splitlines()}


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("seed",type=Path)
    p.add_argument("star",type=Path)
    p.add_argument("majority",type=Path)
    p.add_argument("four",type=Path)
    p.add_argument("output",type=Path)
    a=p.parse_args()
    data=json.loads(a.seed.read_text())["canonical"]
    old={canonical(int(f"{int(s,16):0448b}"[::-1],2)) for s in data}
    new=[keys(q) for q in (a.star,a.majority,a.four)]
    assert len(old)==180 and all(old.isdisjoint(group) for group in new)
    assert [len(group) for group in new]==[159,207,17]
    assert [len(x & y) for x,y in combinations(new,2)]==[17,2,0]
    all_graphs=sorted(old.union(*new))
    assert len(all_graphs)==544
    a.output.write_text("".join(f"{g:0112x}\n" for g in all_graphs))


if __name__=="__main__":
    main()
