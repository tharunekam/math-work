"""Exhaust all fifteen (r mod 3, r mod 5) residue choices independently."""
import argparse
import itertools
import json
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import subprocess


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("core", type=Path)
    parser.add_argument("out", type=Path)
    parser.add_argument("--workers", type=int, default=2)
    args = parser.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    core = args.core.resolve()
    primes = list(map(int, core.read_text().split()))
    assert len(set(primes)) == len(primes) and 3 in primes and 5 in primes

    def solve(pair):
        a, b = pair
        prefix = f"3={a},5={b}"
        dest = args.out / f"{a}-{b}.log"
        if not dest.exists():
            cmd = [str(args.binary.resolve()), "180000", "0", "47", str(core),
                   "100000000", "32", "32768", prefix]
            with dest.with_suffix(".progress").open("w") as progress:
                result = subprocess.run(cmd, check=True, text=True, stdout=subprocess.PIPE,
                                        stderr=progress)
            raw = result.stdout
        else:
            raw = dest.read_text()
        row = dict(field.split("=", 1) for field in raw.split())
        assert row["prefix"] == prefix and row["primes"] == str(len(primes))
        assert (row["pairs"], row["parity"], row["seed"], row["span"], row["sample_cap"]) == (
            "180000", "0", "47", "100000000", "32768")
        assert row["cover"] in {"0", "1"}
        if not dest.exists():
            pending = dest.with_suffix(".tmp")
            pending.write_text(raw)
            pending.replace(dest)
        print(prefix, row["cover"], row["nodes"], flush=True)
        return row

    with ThreadPoolExecutor(max_workers=args.workers) as executor:
        rows = list(executor.map(solve, itertools.product(range(3), range(5))))
    print(json.dumps({"cover": any(int(row["cover"]) for row in rows),
                      "partition_count": len(rows),
                      "summed_nodes": sum(int(row["nodes"]) for row in rows)}))


if __name__ == "__main__":
    main()
