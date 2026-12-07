"""Extract small guarded native-choice incompatibilities from completed partial selections."""
import csv
import functools
import itertools
import json
import random
import struct
from collections import Counter
from pathlib import Path


def canonical(x):
    negative=sum((-(x//3**i%3)%3)*3**i for i in range(7))
    return min(x,negative)


axes=[v for v in range(1,2187) if canonical(v)==v]
index={a:i for i,a in enumerate(axes)}
trits=[tuple(a//3**i%3 for i in range(7)) for a in axes]


def bitset(points):
    return sum(1<<p for p in set(points))


@functools.lru_cache(maxsize=180000)
def outside(a,b):
    if a==b:return 0
    u,v=trits[a],trits[b]
    return bitset(index[canonical(sum((x+s*y)%3*3**i for i,(x,y) in enumerate(zip(u,v))))] for s in (-1,1))


def secants(a,b=None):
    m=0
    for x,y in itertools.combinations(a,2) if b is None else itertools.product(a,b):
        if x!=y:m|=outside(*sorted((x,y)))
    return m


def main():
    fields=list(struct.iter_unpack("<13H",Path("domain.u16").read_bytes()))
    rows=list(csv.DictReader(open("current-913-marks.tsv"),delimiter="\t"))
    groups={}
    for r in rows:
        if r["result"]!="rejected":
            groups.setdefault(int(r["group"]),set()).add((int(r["host"]),int(r["quad"])))
    assert len(groups)==37
    anchors={index[913]}
    for f in ("D112-signed.txt","D112-compulsory-host.txt"):
        for line in Path(f).read_text().splitlines():
            a,v=map(int,line.split())
            if not v:anchors.add(index[a])
    data={}
    for h,q in set.union(*groups.values()):
        p={x for i,x in enumerate(fields[h]) if q>>i&1}
        n=set(fields[h])-p
        assert len(p)==4 and p.isdisjoint(n) and n.isdisjoint(anchors)
        pos=p|anchors
        assert not secants(pos)&bitset(pos)
        data[h,q]=(p,bitset(p),bitset(n),secants(pos))
    rng=random.Random(913);all_nogoods={};corpora=[]
    for inp in sorted(Path(".").glob("walk-base-[1-6].json")):
        model=json.loads(inp.read_text())
        selected=sorted({tuple(x) for x in model["chosen_by_group"].values()})
        claimed={int(x) for x in model["chosen_by_group"]}
        cross={(i,j):secants(data[h][0],data[k][0]) for (i,h),(j,k) in itertools.combinations(enumerate(selected),2)}
        summary=[]
        for g,source in sorted(groups.items()):
            if g in claimed:continue
            candidates=sorted(source);blocking=[]
            for v in candidates:
                pv,V,N,B=data[v]
                singles=[]
                for i,h in enumerate(selected):
                    pp,X,Y,Z=data[h]
                    if h==v:continue
                    if h[0]==v[0] or N&(X|Y) or V&Y or V&Z or X&B:singles.append(i)
                forbidden=[1<<i for i in singles]
                invalid=set(singles)
                for (i,j),extra in cross.items():
                    if i not in invalid and j not in invalid and V&extra:forbidden.append((1<<i)|(1<<j))
                blocking.append(forbidden)
            if any(not f for f in blocking):continue
            best=None;trials=[]
            for t in range(8):
                order=list(range(len(selected)));rng.shuffle(order)
                mask=(1<<len(selected))-1
                for j in order:
                    reduced=mask&~(1<<j)
                    if all(any(pair&reduced==pair for pair in supports) for supports in blocking):mask=reduced
                traces=[next(pair for pair in supports if pair&mask==pair) for supports in blocking]
                support=tuple(selected[k] for k in range(len(selected)) if mask>>k&1)
                # A canonical finite certificate for each alternative is a one- or two-mark local conflict.
                cert={"guard_marks":support,"missing_group":g,"alternative_count":len(candidates),
                      "witness":[[list(v),[list(selected[k]) for k in range(len(selected)) if f>>k&1]]
                                 for v,f in zip(candidates,traces)]}
                code=(g,support)
                if code not in all_nogoods:all_nogoods[code]=cert
                trials.append(len(support))
                if best is None or len(support)<best:best=len(support)
            summary.append((g,best))
        corpora.append({"file":inp.name,"covered":len(claimed),"fully_blocked_remaining":len(summary),"shortest_guards":summary})
    out={"pivot":913,"base_scope":"sample 323; D112=1637; weight 12; 907507-cell input",
         "per_input":corpora,"clauses":list(all_nogoods.values())}
    Path("guarded-native-conflicts-full.json").write_text(json.dumps(out,separators=(",",":")))
    print(json.dumps({"clauses":len(all_nogoods),"guard_sizes":dict(sorted(Counter(len(x["guard_marks"]) for x in all_nogoods.values()).items())),
                      "alternatives_checked":sum(x["alternative_count"] for x in all_nogoods.values()),"per_input":corpora}))
if __name__=="__main__":main()
