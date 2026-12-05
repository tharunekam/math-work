"""Search a disjoint range of bottom-edge patterns and verify any complete placement."""
import argparse
import concurrent.futures
import json
import re
import subprocess
from pathlib import Path


def first_rows(labels, side, interior):
    ways = [1] + [0] * side
    for label in labels:
        if label == interior:
            continue
        for target in range(side, label - 1, -1):
            ways[target] += ways[target - label]
            if label != max(labels) and target > label:
                ways[target] += ways[target - label - 1]
    return ways[side]


def verify_witness(tokens, side, labels):
    count = len(labels)
    geometry = list(map(int, tokens[4:4 + 4 * count]))
    if len(geometry) != 4 * count:
        raise ValueError("incomplete placement")
    cells = bytearray(side * side)
    placement = []
    for i, k in enumerate(labels):
        x, y = geometry[2 * i:2 * i + 2]
        w, h = geometry[2 * count + 2 * i:2 * count + 2 * i + 2]
        if sorted((w, h)) != [k, k + 1] or min(x, y) < 0 or x + w > side or y + h > side:
            raise ValueError(f"invalid oblong {k}")
        for j in range(y, y + h):
            index = side * j + x
            if any(cells[index:index + w]):
                raise ValueError(f"overlap at oblong {k}")
            cells[index:index + w] = bytes([1]) * w
        placement.append([k, x, y, w, h])
    if not all(cells):
        raise ValueError("uncovered cells")
    return placement


def run_shard(shard, total_shards, executable, inventory, directory, budget):
    side, labels = inventory["side"], inventory["labels"]
    total = first_rows(labels, side, min(labels))
    expected = (total + total_shards - 1 - shard) // total_shards
    dest = directory / f"shard-{shard:03}.json"
    record = {"shard":shard, "shards":total_shards, "eligible_rows":expected,
              "rows_exhausted":0, "passes":[], "status":"partial"}
    if dest.exists():
        record = json.loads(dest.read_text())
        if record["shards"] != total_shards or record["eligible_rows"] != expected:
            raise ValueError("incompatible checkpoint")
    while record["status"] == "partial":
        offset = record["rows_exhausted"]
        this_budget = budget * (2 ** record.get("stalls", 0))
        if this_budget >= 2**62:
            raise RuntimeError("single row exceeds supported node limit")
        payload = f"{side} {len(labels)} {this_budget} " + " ".join(f"{k} {k+1}" for k in labels) + "\n"
        command = [str(executable), "--legacy-stream", str(shard), str(total_shards), str(offset)]
        result = subprocess.run(command, input=payload, capture_output=True, text=True, check=True)
        line = result.stdout.strip()
        matched = re.search(r"first_rows (\d+)/(\d+) available (\d+) skipped (\d+)", line)
        if not matched:
            raise ValueError("missing traversal counters")
        exhausted, visited, available, skipped = map(int, matched.groups())
        if available != total or offset != skipped or exhausted > visited or offset + exhausted > expected:
            raise ValueError("inconsistent root traversal")
        parts = line.split()
        state = parts[0]
        if state not in {"partial", "witness", "excluded"}:
            raise ValueError(line)
        if state == "witness":
            record["placement"] = verify_witness(parts, side, labels)
        elif state == "excluded" and offset + exhausted != expected:
            raise ValueError("exclusion did not cover the entire shard")
        record["rows_exhausted"] += exhausted
        record["status"] = state
        record["stalls"] = record.get("stalls", 0) + 1 if state == "partial" and exhausted == 0 else 0
        record["passes"].append({"offset":offset,"budget":this_budget,"stdout":line})
        tmp = dest.with_suffix(".part")
        tmp.write_text(json.dumps(record, indent=2) + "\n")
        tmp.replace(dest)
        print(f"shard {shard}: {state}, {record['rows_exhausted']}/{expected}", flush=True)
    return record


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("executable", type=Path)
    parser.add_argument("inventory", type=Path)
    parser.add_argument("results", type=Path)
    parser.add_argument("--workers", type=int, default=4)
    parser.add_argument("--shards", type=int, default=16)
    parser.add_argument("--budget", type=int, default=4000000)
    parser.add_argument("--start-shard", type=int, default=0)
    parser.add_argument("--end-shard", type=int)
    args = parser.parse_args()
    if min(args.workers, args.shards, args.budget) < 1:
        parser.error("workers, shards, and budget must be positive")
    end = args.shards if args.end_shard is None else args.end_shard
    if not 0 <= args.start_shard < end <= args.shards:
        parser.error("expected a nonempty shard interval within the declared partition")
    inv = json.loads(args.inventory.read_text())
    if not (min(inv["labels"]) + 1 < sorted(inv["labels"])[1] and max(inv["labels"]) + 1 < inv["side"]):
        raise ValueError("smallest tile boundary lemma does not apply")
    args.results.mkdir(parents=True, exist_ok=True)
    with concurrent.futures.ThreadPoolExecutor(max_workers=args.workers) as pool:
        jobs = [pool.submit(run_shard, i, args.shards, args.executable.resolve(), inv, args.results, args.budget)
                for i in range(args.start_shard, end)]
        records = [future.result() for future in jobs]
    summary = {"side":inv["side"],"labels":inv["labels"],"total_shards":args.shards,
               "range":[args.start_shard, end],
               "status":"witness" if any(r["status"] == "witness" for r in records) else
                        "excluded" if len(records) == args.shards else "range_excluded",
               "rows_exhausted":sum(r["rows_exhausted"] for r in records),
               "rows_with_smallest_ruled_out":first_rows(inv["labels"],inv["side"],None) -
                                              first_rows(inv["labels"],inv["side"],min(inv["labels"])),
               "placements":[r["placement"] for r in records if "placement" in r]}
    (args.results / "summary.json").write_text(json.dumps(summary, indent=2) + "\n")


if __name__ == "__main__":
    main()
