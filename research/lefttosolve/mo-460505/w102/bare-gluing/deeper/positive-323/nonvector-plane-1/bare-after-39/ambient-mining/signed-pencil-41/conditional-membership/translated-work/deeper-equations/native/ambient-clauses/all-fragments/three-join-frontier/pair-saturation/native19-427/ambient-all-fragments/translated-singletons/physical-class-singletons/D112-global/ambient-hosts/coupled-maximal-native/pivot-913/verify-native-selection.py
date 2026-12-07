"""Independently verify a concrete list of marked vectors, without Boolean solver output."""
import csv
import itertools
import json
import struct
import sys
from pathlib import Path

def negative(x):
    return sum((-(x//3**i%3)%3)*3**i for i in range(7))

def add(a,b):
    return sum(((a//3**i%3+b//3**i%3)%3)*3**i for i in range(7))

def root(a):
    return min(a,negative(a))

def main():
    rows=list(csv.DictReader(open("simultaneous-913.tsv"),delimiter="\t"))
    valid={(int(r["group"]),int(r["host"]),int(r["quad"])) for r in rows if r["result"]!="rejected"}
    dims=list(struct.iter_unpack("<13H",Path("domain.u16").read_bytes()))
    axes=[a for a in range(1,2187) if root(a)==a]
    z=json.loads(Path(sys.argv[1]).read_text())
    claimed={int(g):tuple(p) for g,p in z["chosen_by_group"].items()}
    assert all((g,*p) in valid for g,p in claimed.items())
    choices=set(claimed.values())
    assert len(choices)==len({h for h,q in choices})
    assert set(claimed)=={g for g,h,q in valid if (h,q) in choices}
    sets={}; short={913}
    for f in ["D112-signed.txt","D112-compulsory-host.txt"]:
        for s in Path(f).read_text().splitlines():
            d,t=map(int,s.split())
            if t==0:short.add(d)
    ordinary=set()
    for h,q in choices:
        physical=tuple(axes[i] for i in dims[h]);sets[h]=set(physical)
        marked={physical[k] for k in range(13) if q>>k&1}
        assert len(marked)==4
        nonshort=sets[h]-marked
        assert ordinary.isdisjoint(nonshort)
        ordinary.update(nonshort);short.update(marked)
    assert ordinary.isdisjoint(short)
    for h,k in itertools.combinations(sets,2):
        cut=sets[h]&sets[k];assert len(cut)<=1 and cut<=short
    for a,b in itertools.combinations(short,2):
        assert not {root(add(a,b)),root(add(a,negative(b)))}&short
    print(json.dumps({"covered_native_groups":len(claimed),"selected_planes":len(choices),
          "marked_short_axes":len(short),"distinct_ordinary_axes":len(ordinary),
          "checked_plane_pairs":len(choices)*(len(choices)-1)//2,
          "checked_short_pairs":len(short)*(len(short)-1)//2,
          "short_axes":sorted(short)},sort_keys=True))
if __name__=="__main__":main()
