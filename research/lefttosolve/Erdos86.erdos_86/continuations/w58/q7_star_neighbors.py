"""Explore single-vertex star replacements on the released Q7 maximizers."""
from collections import Counter
from pathlib import Path
import json
import sys

from q7_axis_closure import canonical, edge_id, FACES


def star_neighbors(graph):
    for vertex in range(128):
        ids = [edge_id(vertex,i) for i in range(7)]
        old = sum(((graph >> e) & 1) << i for i,e in enumerate(ids))
        star = sum(1 << e for e in ids)
        fixed = graph & ~star
        constraints = []
        for i in range(7):
            for j in range(i+1,7):
                far_i = edge_id(vertex^(1<<j),i)
                far_j = edge_id(vertex^(1<<i),j)
                if (graph >> far_i) & (graph >> far_j) & 1:
                    constraints.append((1<<i)|(1<<j))
        for pattern in range(128):
            if pattern.bit_count()<old.bit_count() or any(pattern & f == f for f in constraints):
                continue
            assert pattern.bit_count()==old.bit_count()
            if pattern==old:
                continue
            candidate = fixed | sum(1<<e for i,e in enumerate(ids) if pattern & (1<<i))
            assert candidate.bit_count()==304 and all(candidate&f != f for f in FACES)
            yield candidate


def main():
    data = json.loads(Path(__file__).with_name("q7_orbit_masks.json").read_text())
    seeds = [int(f"{int(mask,16):0448b}"[::-1],2) for mask in data["canonical"]]
    old = {canonical(g) for g in seeds}
    assert len(old)==180
    new = {}
    cache = {}
    edits = Counter()
    classifications = Counter()
    for i,g in enumerate(seeds):
        for h in star_neighbors(g):
            distance = (g^h).bit_count()
            edits[distance]+=1
            if h not in cache:
                cache[h]=canonical(h)
            orbit=cache[h]
            classifications[orbit in old]+=1
            if orbit not in old and orbit not in new:
                new[orbit] = (i,distance,h)
    print("labelled outputs by edge-change distance",sorted(edits.items()))
    print("outputs in released classes",classifications[True],
          "outside released classes",classifications[False])
    print("distinct additional classes",len(new))
    print("additional classes with an empty face",sum(any(not h&f for f in FACES) for h in new))
    if new:
        key=min(new)
        seed,distance,h=new[key]
        print("example source index",seed,"distance",distance,"mask",f"{h:0112x}")
    if len(sys.argv)>1:
        Path(sys.argv[1]).write_text("".join(f"{k:0112x}\n" for k in sorted(new)))


if __name__=="__main__":
    main()
