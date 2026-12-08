"""Check that every native shard covers its exact interval and preserves all cofactor hits."""
import argparse
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent
C = (2**3328 + 1) // ((2**256 + 1) * 13313 * 39937)


def cases():
    source = ROOT.parent.parent / "fixed-primary-overlap" / "complete.json"
    options = json.loads(source.read_text())["finalPairOptions"]
    expected = []
    for o in options:
        j = int(o["j"])
        if o["kind"] == "sibling":
            slope, offset = int(o["j2"]), 1
        else:
            d = int(o["d"])
            slope, offset = j * d, d + 1
        expected.append([j, slope, offset, int(o["firstK"]), int(o["lastK"])])
    actual = [list(map(int, line.split())) for line in (ROOT / "cases.txt").read_text().splitlines()]
    if actual != expected or len(actual) != 10:
        raise ValueError("case table differs from exact paired manifest")
    return actual


def validate(paths, count, complete):
    expected = cases()
    seen = set()
    result = []
    for path in paths:
        for line in path.read_text().splitlines():
            row = json.loads(line)
            i, shard = row["id"], row["shard"]
            if (i, shard) in seen or not 0 <= i < len(expected) or not 0 <= shard < count:
                raise ValueError("duplicate or unknown row")
            seen.add((i, shard))
            j, slope, offset, low, high = expected[i]
            n = high - low + 1
            a, b = low + n * shard // count, low + n * (shard+1) // count - 1
            assert (row["total"], row["firstK"], row["lastK"], row["parameters"]) == (count, a, b, b-a+1)
            assert 0 <= row["candidates"] <= row["parameters"]
            hits = row["congruenceHits"]
            assert hits == sorted(set(hits))
            factors = []
            for k in hits:
                assert a <= k <= b
                r = 13313 + 39936*k
                assert pow(2, 3328, r) == r-1
                if C % r == 0:
                    factors.append(k)
            assert factors == row["divisors"]
            result.append(row)
    if complete and len(seen) != count * len(expected):
        raise ValueError("missing native interval")
    result.sort(key=lambda r:(r["id"],r["shard"]))
    return {"sourceCases": len(expected), "shards": count, "coveredCaseShards": len(result),
            "parameters": sum(r["parameters"] for r in result),
            "modularTests": sum(r["candidates"] for r in result),
            "cofactorHitRows": [r for r in result if r["divisors"]],
            "complete": len(result) == count * len(expected), "rows": result}


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--inputs", type=Path)
    parser.add_argument("--shards", default=8, type=int)
    parser.add_argument("--partial", action="store_true")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    print("authenticated", len(cases()), "paired intervals")
    if args.inputs:
        result = validate(sorted(args.inputs.rglob("shard-*.jsonl")), args.shards, not args.partial)
        if args.output:
            args.output.write_text(json.dumps(result, indent=2) + "\n")
        for k, v in result.items():
            if k != "rows":
                print(k, v)
