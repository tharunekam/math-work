"""Verify the entire 34-slot search against the independently certified 9e18 catalogue."""
import hashlib
import importlib.util
import itertools
import json
import pathlib
import sys

here = pathlib.Path(__file__).resolve().parent
catalogue = json.loads((here / "catalogue-9e18.json").read_text())
grid = pathlib.Path(sys.argv[1])
matrix_dir = pathlib.Path(sys.argv[2])
out = pathlib.Path(sys.argv[3])
spec = importlib.util.spec_from_file_location("split_seven", here / "split-seven.py")
split = importlib.util.module_from_spec(spec)
spec.loader.exec_module(split)
expected_matrix = [
    '20356e435cc45b5d7bf3a267038f79da0f9b69bb694b2f6d87387d02a2f59c3c',
    '821f71959917b9d5f577185325f227a0e891ac20cb8209c840f8a7aaceb89caf'
]
all_rows = [json.loads(p.read_text()) for p in grid.glob("*.json")]
expected = set(itertools.product([0,1],[-1,0,1,2],[-1,0,1,2,3,4]))
assert len(all_rows) == 48 and {(r["parity"],r["three"],r["five"]) for r in all_rows} == expected
parities = []
for p, meta in enumerate(catalogue["parities"]):
    assert meta["height"] == "9000000000000000000" and meta["parity"] == p
    raw = (matrix_dir / f"ninewide-{p}.txt").read_bytes()
    digest = hashlib.sha256(raw).hexdigest()
    assert digest == expected_matrix[p]
    n, free, groups = split.read_matrix(raw)
    assert (n, free, len(groups)) == (meta["shifts"], 4, meta["retained_primes"])
    fib = [1,2]
    while fib[-1] < int(meta["height"]):
        fib.append(fib[-2]+fib[-1])
    shifts = {s + t*t for s in fib for t in fib if s+t*t <= int(meta["height"]) and (s%2 or t%2) and (s+t*t)%2 != p}
    assert len(shifts) == n and max(shifts) == int(meta["largest_shift"]) and max(shifts)+3 == int(meta["least_floor"])
    cases = sorted((r for r in all_rows if r["parity"]==p),key=lambda r:(r["three"],r["five"]))
    for row in cases:
        assert row["budget"] == 34 and row["feasible"] is False and row["nodes"]>0
        if "seven_partitions" in row:
            children = row["seven_partitions"]
            assert len(children)==8 and {r["seven"] for r in children} == set(range(-1,7))
            for r in children:
                choices = {3:row["three"],5:row["five"],7:r["seven"]}
                assert r["parity"]==p and r["budget"]==34 and (r["three"],r["five"])==(row["three"],row["five"])
                assert r["feasible"] is False and r["nodes"]>0 and r["reduced_budget"]==34-sum(x>=0 for x in choices.values())
                reduced = split.materialize(n,free,groups,choices)
                assert r["matrix_sha256"] == digest and r["reduced_matrix_sha256"]==hashlib.sha256(reduced).hexdigest()
            for k in ("cuts","nodes"):
                assert sum(c[k] for c in children) == row[k]
    parities.append(dict(parity=p, shifts=n, explicit_primes=len(groups), largest_shift=meta["largest_shift"], floor=meta["least_floor"], matrix_sha256=digest, nodes=sum(r["nodes"] for r in cases), cuts=sum(r["cuts"] for r in cases), split_branches=sum("seven_partitions" in r for r in cases), shards=cases))
res=dict(height="9000000000000000000", budget=34, free_capacity=4,
    scope="Every odd prime is eligible. No prime-rank or period restrictions are used. Large residue classes are enumerated explicitly; every other chosen prime receives four arbitrary free shifts.",
    claim="For n at least the indicated same-parity floor, at least 35 distinct odd primes occur as least prime factors among positive odd residuals n-s-t^2 of admissible positive Fibonacci numbers s,t. Consequently any full AP cover needs at least 35 distinct odd primes. Neither statement asserts primality of any residual.",
    catalogue_git_blob="a6b9326594a74b03d1f5c15d20e6761d020c32fe", solver_git_blob="bfc6745ba89a66c9ed7807dd02a4d63642a880ba", validator_git_blob="f89fb1c2dd73f41f8c15cb29c7c44335695a1740", seven_splitter_git_blob="3a8af06bcdf5eca6156cd32d8fc95092b3ff2010",
    matrix_generator="node export-wide.js 9000000000000000000 PARITY > matrix-PARITY.txt",
    native_build="c++ -std=c++20 -O3 -march=native fast-count.cpp -o fast-count",
    replay="python3 run-native.py ./fast-count matrix-PARITY.txt PARITY 34 result_grid",
    split_replay="python3 split-seven.py ./fast-count matrix-PARITY.txt PARITY 34 THREE FIVE result_grid prime7_grid",
    verification="Collector compares all 48 partition keys, every negative answer, all prime-7 subpartition reduced matrix SHA256s and remaining budgets, both original matrix SHA256s and independently enumerates the admissible shift heights and counts.", parities=parities)
out.write_text(json.dumps(res, separators=(",",":"))+"\n")
for r in parities:print({k:v for k,v in r.items() if k!="shards"})
