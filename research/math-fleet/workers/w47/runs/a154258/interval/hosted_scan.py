"""Check one contiguous interval of Sun's parity-strengthened A154258 conjecture."""
import argparse
import json
from pathlib import Path
import subprocess


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("shard", type=int, choices=range(1, 10))
    args = parser.parse_args()
    low = 107 if args.shard == 1 else 100 * args.shard
    high = 100 * (args.shard + 1)
    total = 0
    while low < high:
        end = min(high, low + 5)
        lo, hi = low * 10**9 + 1, end * 10**9
        for parity in ("odd", "even"):
            cmd = [str(args.binary.resolve()), str(lo), str(hi), parity]
            print("command", *cmd, flush=True)
            result = subprocess.run(cmd, capture_output=True, text=True)
            print(result.stdout, end="", flush=True)
            if result.stderr:
                print(result.stderr, end="", flush=True)
            if result.returncode:
                raise SystemExit(result.returncode)
            lines = result.stdout.splitlines()
            assert len(lines) == 1
            row = dict(field.split("=") for field in lines[0].split())
            count = (hi - lo + 1) // 2
            assert int(row["low"]) == lo and int(row["high"]) == hi
            assert row["parity"] == parity and int(row[parity + "_count"]) == count
            assert int(row["small_shift_hits"]) + int(row["large_shift_hits"]) == count
            assert int(row["uncovered"]) == 0
            total += count
        low = end
    initial = 107 if args.shard == 1 else 100 * args.shard
    assert total == (high - initial) * 10**9
    print(json.dumps({"lo": initial * 10**9 + 1, "hi": high * 10**9,
                      "total_inputs": total, "uncovered": 0}))


if __name__ == "__main__":
    main()
