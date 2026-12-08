"""Replay complete four-cycle certificates on the four new diagonal seed batches."""
from fractions import Fraction
from pathlib import Path
from itertools import combinations
import gzip
import hashlib
import json
from cycle_ratios import orderings, plan, qroot
from split_support import cval

def collect(source):
    orders = list(orderings(5))
    support_cases = 0
    for rest in combinations(range(1, 16), 7):
        support = (0, *rest)
        assert any(len({(cval(s,(a,d)), cval(s,(b,c))) for s in support}) < 4
                   for a,b,c,d in orders)
        support_cases += 1
    batches = {}
    totals = dict(grids=0, ordered_splits=0, unsigned=0, signed_survivors=0,
                  old_offsets=0, additional_four=0, additional_five=0)
    for seed in sorted(source.glob("novel-diagonal-*.json")):
        seed_hash = hashlib.sha256(seed.read_bytes()).hexdigest()
        tables = json.loads(seed.read_bytes())
        records = []
        for i, (known, roots, _) in enumerate(tables, 1):
            f = source / "diagonal-cycle" / f"{seed.stem}-{i}.json"
            r = json.loads(f.read_bytes())
            assert r["table"] == i and r["seeds_sha256"] == seed_hash
            assert [tuple(p["order"]) for p in r["plans"]] == orders
            assert all(plan(roots, order)[-1] == p["primitive_unsigned_ratios"]
                       for order,p in zip(orders,r["plans"]))
            for label, field, summed in [("unsigned","total_primitive_unsigned_ratios","primitive_unsigned_ratios"),
                                         ("signed_survivors","total_signed_square_survivors","signed_square_survivors")]:
                assert sum(p[summed] for p in r["plans"]) == r[field]
                totals[label] += r[field]
            old = {Fraction(x)**2 - roots[0]**2 for x in known}
            assert r["known_rows"] == len(old) == 4
            assert all(qroot(t + z*z) is not None for t in old for z in roots)
            for num, den, hits in r["additional_rows"]:
                t = Fraction(num,den)
                assert t not in old and [j for j,z in enumerate(roots) if qroot(t+z*z) is not None] == hits
                assert len(hits) in (4,5)
                totals["additional_four" if len(hits) == 4 else "additional_five"] += 1
            totals["old_offsets"] += len(old)
            totals["ordered_splits"] += len(orders)
            totals["grids"] += 1
            records.append(r)
        batches[seed.name] = dict(seed_sha256=seed_hash, receipts=records)
    assert totals["grids"] == 14
    return dict(support_limit=8, eight_word_supports=support_cases, totals=totals, batches=batches)

if __name__ == "__main__":
    source = Path(__file__).resolve().parent
    result = collect(source)
    data = json.dumps(result, separators=(",",":")).encode() + b"\n"
    output = source / "diagonal-fourteen-eight.json.gz"
    output.write_bytes(gzip.compress(data,mtime=0))
    assert gzip.decompress(output.read_bytes()) == data
    print(result["totals"])
