"""Recover the W02 frontier and prove disjointness with signed literal witnesses."""
import argparse
import gzip
import hashlib
import itertools
import json
from pathlib import Path


def signed_witness(left,right):
    against = {-v for v in right}
    return next(v for v in left if v in against)


def main(raw_path, ledger_path):
    raw = gzip.decompress(raw_path.read_bytes())
    assert hashlib.sha256(raw).hexdigest() == "3f15604b434f2ebb3e668e20292d4850ea36c57a13d99a1498794e77bd17741a"
    old = json.loads(raw)
    ledger_raw = ledger_path.read_bytes()
    assert hashlib.sha256(ledger_raw).hexdigest() == "10ebcdee9fed98a05c4b9d8b3466a55931128a04b5b65756b536ff330d864c19"
    ledgers = [row["cube"] for row in json.loads(ledger_raw)]
    cubes = old["pending"]
    assert len(cubes)==53 and len(ledgers)==488
    common = sorted(set.intersection(*(set(c) for c in ledgers)),key=abs)
    frontier = []
    for i,c in enumerate(cubes):
        assert all(-v not in c for v in c)
        w = signed_witness(c,common)
        assert all(-w in row for row in ledgers)
        frontier.append({"index":i,"cube":c,"opposite_to_every_frozen_guard":w})
    pairwise = [[i,j,signed_witness(cubes[i],cubes[j])] for i,j in itertools.combinations(range(53),2)]
    return {"source_sha256":hashlib.sha256(raw).hexdigest(),"count":53,
            "frozen_guard_count":488,"shared_by_all_frozen_guards":common,
            "frontier_vs_frozen_pairs":53*488,"frontier_pair_count":len(pairwise),
            "frontier":frontier,"frontier_pair_witnesses":pairwise}


if __name__ == "__main__":
    p=argparse.ArgumentParser()
    p.add_argument("source",type=Path)
    p.add_argument("ledger",type=Path)
    a=p.parse_args()
    print(json.dumps(main(a.source,a.ledger),separators=(",",":")))
