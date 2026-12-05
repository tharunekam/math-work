"""Complete finite search for a fixed prefix using the certified small side catalogue."""
from collections import Counter, defaultdict
from functools import lru_cache
from math import isqrt
import json
import subprocess


def classify_prefix(n, catalogue, solver, *, budget=5_000_000):
    full = (1 << n) - 1
    area = n * (n + 1) * (n + 2) // 3
    small = {s: [m for m in masks if not (m & ~full)] for s, masks in catalogue.items()}

    @lru_cache(None)
    def subsets(mask, target, minimum, maximum):
        labels = [k for k in range(1, n + 1) if mask >> (k - 1) & 1]
        mid = len(labels) // 2

        def half(items):
            result = [(0, 0, 0)]
            for k in items:
                bit = 1 << (k - 1)
                weight = k * (k + 1)
                result += [(a + weight, c + 1, m | bit) for a, c, m in result
                           if a + weight <= target and c < maximum]
            return result

        table = defaultdict(list)
        for a, c, m in half(labels[:mid]):
            table[a].append((c, m))
        return [m | q for a, c, m in half(labels[mid:]) for h, q in table[target-a]
                if minimum <= c + h <= maximum]

    def tuples(left, boards, minimum=16):
        if not boards:
            if not left:
                yield ()
            return
        for side in range(minimum, isqrt(left // boards) + 1, 2):
            for tail in tuples(left - side * side, boards - 1, side):
                yield (side, *tail)

    candidates = {}
    incoming = {}
    for count in range(2, n // 7 + 1):
        for sides in tuples(area, count):
            size = len(candidates)
            def enumerate_boards(left, ordinal, known, unchecked):
                remaining = len(sides) - ordinal
                if left.bit_count() < 7 * remaining:
                    return
                side = sides[ordinal]
                if side <= 40:
                    for mask in small.get(side, ()):
                        if left & mask != mask:
                            continue
                        if known and known[-1][0] == side and mask <= known[-1][1]:
                            continue
                        rest = left ^ mask
                        if remaining == 1:
                            if not rest:
                                candidates.setdefault((sides, ()), (known + ((side, mask),), ()))
                        else:
                            enumerate_boards(rest, ordinal+1, known + ((side, mask),), unchecked)
                    return
                if remaining == 1:
                    if left.bit_length() >= side:
                        return
                    ordered = tuple(sorted(unchecked + ((side, left),)))
                    candidates.setdefault((sides, ordered), (known, ordered))
                    return
                capacity = left.bit_count() - 7 * (remaining-1)
                for mask in subsets(left, side*side, 7, capacity):
                    if mask.bit_length() >= side:
                        continue
                    if unchecked and unchecked[-1][0] == side and mask <= unchecked[-1][1]:
                        continue
                    enumerate_boards(left ^ mask, ordinal+1, known, unchecked + ((side, mask),))
            enumerate_boards(full, 0, (), ())
            incoming[str(sides)] = len(candidates) - size

    pending = list(candidates.values())
    checked = {}
    positive = {}
    def parse_witness(side, mask, output):
        labels = [k for k in range(1, n + 1) if mask >> (k-1) & 1]
        numbers = [int(v) for v in output.split(" first_rows ")[0].split()[4:]]
        count = len(labels)
        assert len(numbers) == 4 * count
        grid = bytearray(side * side)
        result = []
        for i, k in enumerate(labels):
            x, y = numbers[2*i:2*i+2]
            w, h = numbers[2*count+2*i:2*count+2*i+2]
            assert min(w, h) == k and max(w, h) == k+1
            assert 0 <= x and 0 <= y and x+w <= side and y+h <= side
            result.append([k,x,y,w,h])
            for j in range(y, y+h):
                for v in range(x, x+w):
                    grid[j*side+v] += 1
        assert min(grid) == max(grid) == 1
        return result

    rounds = []
    while pending:
        freq = Counter(board for _, required in pending for board in required if board not in checked)
        selected = set()
        for _, required in pending:
            todo = [x for x in required if x not in checked]
            if todo:
                selected.add(min(todo, key=lambda x: (x[1].bit_count(), -freq[x], x)))
        if not selected:
            break
        jobs = sorted(selected)
        inputs = []
        for side, mask in jobs:
            labels = [k for k in range(1,n+1) if mask >> (k-1) & 1]
            inputs.append(f"{side} {len(labels)} {budget} " + " ".join(f"{k} {k+1}" for k in labels))
        outputs = solver("\n".join(inputs) + "\n").splitlines()
        assert len(outputs) == len(jobs)
        for key, output in zip(jobs, outputs):
            checked[key] = output
            if output.startswith("witness "):
                positive[key] = parse_witness(*key, output)
        before = len(pending)
        pending = [(known, req) for known, req in pending if not any(checked.get(k, "").startswith("excluded ") for k in req)]
        rounds.append([before, len(jobs), len(pending)])
    full_witnesses = []
    for known, required in pending:
        if all(k in positive for k in required):
            combined = [positive[k] for k in required]
            for side, mask in known:
                labels = [k for k in range(1,n+1) if mask >> (k-1) & 1]
                inp = f"{side} {len(labels)} {budget} " + " ".join(f"{k} {k+1}" for k in labels) + "\n"
                text = solver(inp)
                assert text.startswith("witness "), text
                combined.append(parse_witness(side, mask, text))
            assert sorted(point[0] for board in combined for point in board) == list(range(1,n+1))
            full_witnesses.append(combined)
    return {"n":n, "all_side_tuples":incoming, "area_partitions":len(candidates), "rounds":rounds,
            "solver_statuses":dict(Counter(v.split()[0] for v in checked.values())),
            "solver_visits":sum(int(v.split()[1]) for v in checked.values()),
            "pending_partitions":len(pending), "full_witnesses":full_witnesses,
            "positive_subboards":[[s,hex(m),p] for (s,m),p in positive.items()],
            "raw": [[s,hex(m),v] for (s,m),v in checked.items()]}

if __name__ == "__main__":
    import argparse
    import base64
    import gzip
    import hashlib
    from pathlib import Path

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--atlas", type=Path, required=True)
    parser.add_argument("--solver", type=Path, required=True)
    parser.add_argument("--prefix", type=int, required=True)
    parser.add_argument("--output", type=Path, required=True)
    opt = parser.parse_args()
    data = json.loads(opt.atlas.read_text())
    compressed = base64.b64decode(data["gzip_base64"])
    assert hashlib.sha256(compressed).hexdigest() == "e3e396c5139339a01b9bba3caea77767a9bb2242c0a4c2205eda5dacee001a50"
    catalog = defaultdict(list)
    last = delta = shift = entries = 0
    for byte in gzip.decompress(compressed):
        delta |= (byte & 127) << shift
        if byte & 128:
            shift += 7
            continue
        last += delta
        shift = delta = 0
        entries += 1
        if last.bit_length() > 39:
            continue
        area = sum(k * (k+1) for k in range(1, 40) if last >> (k-1) & 1)
        side = isqrt(area)
        assert side * side == area
        if side <= 40:
            catalog[side].append(last)
    assert entries == 40299
    # Complete geometric side enumerations at 0949ca3d.../packing/r121/
    # atlas_residual_small38.json and atlas_residual_small40_44.json.
    expected = {16:1,18:1,20:1,22:2,24:3,26:1,28:7,30:9,32:9,34:7,36:17,38:25,40:34}
    assert {s: len(items) for s, items in catalog.items()} == expected

    def native(input_text):
        return subprocess.check_output([str(opt.solver.resolve()), "--rotate"], text=True, input=input_text)

    fixture = native("16 7 1000000 2 3 3 4 4 5 5 6 6 7 7 8 9 10\n6 2 1000000 2 3 5 6\n").splitlines()
    assert fixture[0].startswith("witness ") and fixture[1].startswith("excluded ")
    report = classify_prefix(opt.prefix, catalog, native)
    report["native_fixtures"] = fixture
    opt.output.write_text(json.dumps(report, separators=(",",":")) + "\n")
    print(json.dumps({k:v for k,v in report.items() if k not in {"raw","positive_subboards"}}))
