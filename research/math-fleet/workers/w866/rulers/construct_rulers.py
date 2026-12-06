"""Construct and independently check contiguous crops of integer Sidon rulers.

Read the archived phase rows. Only prime fields are used. The finite result
depends only on the final integer coordinates and their distinct differences.
"""
from argparse import ArgumentParser
from hashlib import sha256
from itertools import combinations, combinations_with_replacement
import json
from math import gcd, isqrt
from pathlib import Path

ARCHIVE = "b03260849bdf5d96adc93365f5652503e65673084cd99d9d6c10edf7dfe5aec1"

def field_row(row):
    q, p, e, h, t, n, u, v = row
    if not (p == q and e == 1 and h == 0 and q > 1
            and all(q % j for j in range(2, isqrt(q)+1))):
        raise ValueError(f"invalid prime at {q}")
    first = u, v
    hits = []
    for i in range(q*q-1):
        if u == 1:
            hits.append(i)
        u, v = v, (t*v-n*u)%q
    assert (u, v) == first and len(hits) == q
    return hits

def check_marks(a):
    assert a and a[0] == 1 and all(x < y for x,y in zip(a,a[1:]))
    differences = {y-x for x,y in combinations(a,2)}
    sums = {x+y for x,y in combinations_with_replacement(a,2)}
    k = len(a)
    assert len(differences) == k*(k-1)//2 and len(sums) == k*(k+1)//2
    return len(differences), len(sums)

def generate(path, lo, hi, multiplier, depth):
    payload = path.read_bytes()
    assert sha256(payload).hexdigest() == ARCHIVE
    rows = [tuple(map(int,line.split())) for line in payload.splitlines()]
    assert len(rows) == 6631
    opts = {}
    best = {m:None for m in range(lo,hi+1)}
    for row in rows:
        q = row[0]
        if not (lo <= q <= hi+depth and q == row[1] and row[2] == 1):
            continue
        hits = field_row(row)
        mod = q*q-1
        for d in range(1,multiplier+1):
            if gcd(d,mod) != 1:
                continue
            marks=sorted(d*i%mod for i in hits)
            twice=marks+[i+mod for i in marks]
            opts[q,d]=twice
            for m in range(max(lo,q-depth),min(hi,q)+1):
                width,start=min((twice[j+m-1]-twice[j]+1,j) for j in range(q))
                cand=(width,q,d,start)
                if best[m] is None or cand < best[m]:
                    best[m]=cand
    assert all(best.values())
    padding=min((m-1)**2-c[0] for m,c in best.items())
    if padding < 5:
        raise ValueError(f"uncovered sizes: {[m for m,c in best.items() if (m-1)**2-c[0]<5]}")
    # For each permissible multiplier and linear cut, record all sizes fitting
    # the common padding. One source can then certify many sizes.
    options={}
    for (q,d),twice in opts.items():
        masks=[0]*q
        for m in range(max(lo,q-depth),min(hi,q)+1):
            bit=1<<(m-lo)
            cap=(m-1)**2-padding
            for j in range(q):
                if twice[j+m-1]-twice[j]+1 <= cap:
                    for s in range(q-m+1):
                        masks[(j-s)%q] |= bit
        options.update({(q,d,j):v for j,v in enumerate(masks) if v})
    missing=(1<<(hi-lo+1))-1
    sources={}
    crops={}
    ds=ss=0
    while missing:
        (q,d,j),mask=max(options.items(),key=lambda kv:((kv[1]&missing).bit_count(),tuple(-v for v in kv[0])))
        assert mask & missing
        twice=opts[q,d]
        a=[v-twice[j]+1 for v in twice[j:j+q]]
        check_marks(a)
        key=f"q{q}d{d}c{j}"
        sources[key]=a
        for m in range(lo,hi+1):
            if not (mask & missing & (1<<(m-lo))):
                continue
            width,start=min((a[i+m-1]-a[i]+1,i) for i in range(q-m+1))
            offset=a[start]-1
            crop=[v-offset for v in a[start:start+m]]
            assert len(crop)==m and crop[-1]==width <= (m-1)**2-padding
            dc,sc=check_marks(crop)
            ds+=dc
            ss+=sc
            crops[m]=[key,start,offset,width]
        missing &= ~mask
    return {"source_archive_sha256":ARCHIVE,"lo":lo,"hi":hi,"max_multiplier":multiplier,
            "max_removed_marks":depth,"padding":padding,"sizes":len(crops),
            "tight_sizes":[m for m,c in best.items() if (m-1)**2-c[0]==padding],
            "distinct_positive_differences_checked":ds,"distinct_unordered_sums_checked":ss,
            "sources":sources,"crops":dict(sorted(crops.items()))}

if __name__ == "__main__":
    p=ArgumentParser()
    p.add_argument("archive",type=Path)
    p.add_argument("out",type=Path)
    p.add_argument("--lo",type=int,default=314)
    p.add_argument("--hi",type=int,default=513)
    p.add_argument("--multiplier",type=int,default=37)
    p.add_argument("--depth",type=int,default=30)
    a=p.parse_args()
    data=generate(a.archive,a.lo,a.hi,a.multiplier,a.depth)
    a.out.write_text(json.dumps(data,separators=(",",":"))+"\n")
    print(json.dumps({**{k:v for k,v in data.items() if k not in ("sources","crops")},
                     "sources":len(data["sources"]), "bytes":a.out.stat().st_size}))
