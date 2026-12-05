"""Regenerate exact palettes and check every subset size from eight to the full set."""
import argparse
import hashlib
import json
import math
import subprocess
from pathlib import Path

from mixed import palettes

ROOT = Path(__file__).resolve().parent


def run(pair, baseline, executable):
    m, k = map(int, pair.split(","))
    patterns, _ = palettes(m, k)
    ordered = sorted(patterns)
    packed = json.dumps(ordered, separators=(",", ":")).encode()
    digest = hashlib.sha256(packed).hexdigest()
    earlier = next((item for item in baseline if (item["m"], item["k"]) == (m, k)), None)
    if earlier:
        assert digest == earlier["palette_sha256"]
        assert len(ordered) == earlier["partitions"]
    sites = m + k + 1
    data = [f"{sites} {len(ordered)}", *(" ".join(map(str, row)) for row in ordered)]
    result = subprocess.run([executable], input="\n".join(data) + "\n", text=True,
                            capture_output=True, check=True)
    if result.stderr:
        raise ValueError(result.stderr[:1000])
    rows = []
    for line in result.stdout.splitlines():
        n, checks, hits, minimum = map(int, line.split())
        row = dict(n=n, subsets=math.comb(sites, n), checks=checks, hits=hits, min_rare=minimum)
        assert checks == len(ordered) * row["subsets"] and hits == 0
        if earlier and n <= 10:
            assert row == earlier["results"][n-8]
        rows.append(row)
    assert [r["n"] for r in rows] == list(range(8, sites+1))
    return dict(m=m, k=k, partitions=len(ordered), palette_sha256=digest, results=rows)


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("pairs", nargs="+")
    ap.add_argument("--baseline", type=Path, required=True)
    ap.add_argument("--checker", type=Path, required=True)
    args = ap.parse_args()
    baseline = json.loads(args.baseline.read_text())["results"]
    for pair in args.pairs:
        print(json.dumps(run(pair, baseline, args.checker.resolve()), sort_keys=True), flush=True)
