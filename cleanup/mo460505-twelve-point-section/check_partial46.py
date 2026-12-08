"""Verify the 46-point marked table and its sharp obstruction to adding a point."""
import argparse
import gzip
import hashlib
import itertools
import json
from pathlib import Path
import runpy


def first_partition(remaining, by_point, masks):
    if not remaining:
        return ()
    best = None
    for p, labels in enumerate(by_point):
        if not (remaining >> p) & 1:
            continue
        usable = [j for j in labels if masks[j] & remaining == masks[j]]
        if not usable:
            return None
        if best is None or len(usable) < len(best):
            best = usable
            if len(best) == 1:
                break
    for j in best:
        tail = first_partition(remaining ^ masks[j], by_point, masks)
        if tail is not None:
            return (j, *tail)
    return None


def check_original(table, catalogue, prior):
    library = runpy.run_path(str(Path(__file__).with_name("replay_witnesses.py")))
    cyclic = library["sections"]()
    traded = sorted(set.union(*(library["trades_by_support"](s) for s in cyclic)))
    first,hole,sec,_,_,five = prior[0]
    assert (first,hole,sec) == (table["table"],table["holes"],table["traded_section"])
    factors = next(t["factors"] for t in catalogue if t["starters"][0] == first)
    survivors = sorted(set(range(14)).difference(hole))
    assert survivors == table["surviving_vertex_order"]
    expected = [
        [s]+sorted(13+survivors.index(v) for v in pair if v in survivors)
        for s,factor in enumerate(factors) for pair in factor
    ] + [list(t) for t in traded[sec]] + [[] for _ in range(26)]
    original = table["blocks"]
    assert expected == [[p for p in line if p < 25] for line in original]
    common, = [j for j,b in enumerate(expected[:91]) if len(b) == 1]
    for i, raw in enumerate(five):
        projection = sum(1 << j for j,b in enumerate(original[:117]) if 25+i in b)
        assert projection == int(raw,16) | (1 << common)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("catalogue", type=Path)
    parser.add_argument("table", type=Path)
    parser.add_argument("traded_witnesses", type=Path)
    args = parser.parse_args()
    data = args.catalogue.read_bytes()
    assert hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest() == "5ba78e042242b3eb37dd882834e214172cfd4561"
    prior = gzip.decompress(args.traded_witnesses.read_bytes())
    assert hashlib.sha256(prior).hexdigest() == "eb7e2e80bf9467c6a4b9f7796d3eebe4ec4953375ad1185746dd60229f157fba"
    table = json.loads(args.table.read_text())
    check_original(table, json.loads(data), json.loads(prior))
    blocks = table["blocks"]
    n = 30+table["additional_points"]
    assert n == 46 and len(blocks) == 143 and table["first_exterior_point"] == 25
    assert all(b == sorted(set(b)) and len(b)<=6 and all(0<=p<n for p in b) for b in blocks)
    by_point = [[j for j,b in enumerate(blocks) if p in b] for p in range(n)]
    assert all(len(labels)==13 for labels in by_point)
    covered = [pair for line in blocks for pair in itertools.combinations(line,2)]
    assert sorted(covered) == list(itertools.combinations(range(n),2))
    for p in range(25,n):
        t = sum(p in b for b in blocks[91:117])
        assert t == (1 if 26<=p<=29 else 2)
    print(f"{n} points, 143 labelled blocks, 13 blocks per point, {len(covered)} distinct pairs.")

    masks = [sum(1<<p for p in b) for b in blocks]
    full = (1<<n)-1
    assert first_partition(full, by_point, masks) is None
    assert all(first_partition(full^(1<<p), by_point, masks) is None for p in range(n))
    witness = table["near_parallel_class"]
    seen = set()
    assert len(witness["block_labels"]) == len(set(witness["block_labels"])) == 13
    for j in witness["block_labels"]:
        assert 0<=j<len(blocks) and len(blocks[j])<=5 and seen.isdisjoint(blocks[j])
        seen.update(blocks[j])
    assert sorted(set(range(n)).difference(seen)) == witness["omitted_points"] == [17,23]
    assert len(seen) == 44
    print("Maximum coverage by pairwise disjoint block traces is 44 points.")
    print("No extension by one point can preserve the incidences of these 46 points.")


if __name__ == "__main__":
    main()
