"""Check root candidates from finished anchor ledger lines in each hosted shard."""
import json
from pathlib import Path
import subprocess
import sys
import time


def verify_square(side, mask, placements):
    seen = occupied = 0
    for i, (k, x, y, w, h) in enumerate(placements):
        assert k >= 1 and sorted((w, h)) == [k, k + 1]
        assert 0 <= x <= side - w and 0 <= y <= side - h
        bit = 1 << (k - 1)
        assert not seen & bit
        seen |= bit
        occupied += w * h
        for _, xx, yy, ww, hh in placements[:i]:
            assert x + w <= xx or xx + ww <= x or y + h <= yy or yy + hh <= y
    assert occupied == side * side and seen == mask


def main():
    shard_dir, engine, output = map(Path, sys.argv[1:])
    output.mkdir(parents=True, exist_ok=True)
    cut = time.monotonic() + 780
    candidates = {}
    for ledger in sorted(shard_dir.glob("*/anchors.tsv")):
        for line in ledger.read_text().splitlines():
            fields = line.split("\t")
            if fields[0] != "R":
                continue
            n, side, count = map(int, fields[1:4])
            residual = int(fields[4], 16)
            fixed = [int(v, 16) for v in fields[5:]]
            base = residual
            for m in fixed:
                assert not base & m
                base |= m
            assert base == (1 << n) - 1 and residual.bit_count() == count
            candidates.setdefault((side, residual), (n, fields[5:]))
    results = []
    for (side, mask), (n, fixed) in sorted(candidates.items(), key=lambda pair: pair[0][1].bit_count()):
        result = dict(n=n, fixed=fixed, side=side, residual=format(mask, "x"), shards=[])
        if mask == 0:
            result["status"] = "full-catalogue-cover"
        else:
            remaining = [k+1 for k in range(mask.bit_length()) if mask >> k & 1]
            for corner in remaining:
                budget = min(75, cut - time.monotonic())
                if budget < 1:
                    break
                try:
                    stdout = subprocess.check_output(
                        ["node", str(engine), str(side), format(mask, "x"), str(corner)],
                        text=True, timeout=budget)
                    part = json.loads(stdout)
                except subprocess.TimeoutExpired:
                    result["shards"].append([corner, "limited"])
                    continue
                result["shards"].append([corner, part["status"], part["nodes"]])
                if part["status"] == "found":
                    verify_square(side, mask, part["tiles"])
                    result.update(status="verified-residual-coordinates", tiles=part["tiles"])
                    break
            if "status" not in result:
                done = len(result["shards"]) == len(remaining) and all(
                    s[1] == "exhausted" for s in result["shards"])
                result["status"] = "excluded" if done else "incomplete"
        results.append(result)
    report = {"ledgers": len(list(shard_dir.glob("*/anchors.tsv"))), "results": results}
    (output / "verified.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({"ledgers": report["ledgers"], "candidates": len(results),
                      "positive": sum(x["status"] in ("full-catalogue-cover",
                                     "verified-residual-coordinates") for x in results)}))


if __name__ == "__main__":
    main()
