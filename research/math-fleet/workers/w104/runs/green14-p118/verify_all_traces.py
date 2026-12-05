"""Build all terminal lanes by filling contiguous DFS intervals and replay both geometries."""
import argparse
import hashlib
import json
from pathlib import Path
import sys
import time

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here / "upstream"))
from packed import N, pack, propagate, row_reference

def check(trace, route):
    pins = [(118, True), (217, True)] + [(p, False) for p in range(108, 118)] + route
    w = trace.count(255)
    if not w or len(trace) != 2*w-1:
        raise ValueError("invalid full tree")
    mask = (1 << w) - 1
    r, b = [[0] * N for _ in range(2)]
    for p, color in pins:
        (r if color else b)[p] = mask
    cursor = 0
    def fill(lo):
        nonlocal cursor
        point = trace[cursor]
        cursor += 1
        if point == 255:
            return lo + 1
        if point >= N:
            raise ValueError("out-of-range split")
        mid = fill(lo)
        hi = fill(mid)
        r[point] |= ((1 << (mid-lo)) - 1) << lo
        b[point] |= ((1 << (hi-mid)) - 1) << mid
        return hi
    if fill(0) != w or cursor != len(trace):
        raise ValueError("inconsistent leaf numbering")
    if any(ri & bi for ri, bi in zip(r,b)):
        raise ValueError("a raw cube assigned opposite colors")
    start = time.perf_counter()
    a = propagate(w, pack(r,w), pack(b,w))
    time_packed = time.perf_counter() - start
    start = time.perf_counter()
    c = row_reference(w,r,b)
    time_rows = time.perf_counter() - start
    if a[0] != 0 or c[0] != 0 or a[3] != c[3]:
        raise ValueError(f"different outcomes or survivors: {a[0]}, {c[0]}")
    return {"terminal_cubes":w, "sweeps":a[3], "survivors":0,
            "trace_sha256":hashlib.sha256(trace).hexdigest(),
            "word_seconds":round(time_packed,3),"row_seconds":round(time_rows,3)}

if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("directory", type=Path)
    parser.add_argument("--shard", type=int, default=0)
    parser.add_argument("--shards", type=int, default=1)
    options = parser.parse_args()
    dest = options.directory
    paths = json.loads((dest/"paths.json").read_text())
    counts = dest/"lane-counts.txt"
    expected = sorted(map(int, paths))
    selected = expected[options.shard::options.shards]
    progress = dest/f"replay-{options.shard}-of-{options.shards}.jsonl"
    completed = {row["id"] for row in map(json.loads,progress.read_text().splitlines())} if progress.exists() else set()
    for leaf in selected:
        if leaf in completed:
            continue
        # A line is emitted only after the writer has closed and measured the trace.
        while not counts.exists() or not any(x.split()[0] == str(leaf) for x in counts.read_text().splitlines()):
            time.sleep(2)
        result = check((dest/"traces"/str(leaf)).read_bytes(), paths[str(leaf)])
        result["id"] = leaf
        with progress.open("a") as out:
            out.write(json.dumps(result,separators=(",",":"))+"\n")
        if (len(completed)+1) % 35 == 0:
            print(f"{len(completed)+1}/{len(selected)} residuals",flush=True)
        completed.add(leaf)
