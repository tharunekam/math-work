"""Compare every compact geometry with its original, then audit every generated color independently."""
from collections import Counter
from hashlib import sha256
from io import BytesIO
import json
from pathlib import Path
import subprocess
import sys
from zipfile import ZipFile

HERE = Path(__file__).resolve().parent
PREFIX = Path("research/lefttosolve/Erdos19.erdos_19")
EXPECTED = json.loads((HERE / "original-receipt.json").read_bytes())
LOWER = "72dcb59b57adc64d1d728485c065d18789731e6c"
UPPER = "c8387a858fde3a71b525dd0ccb140ab2ff8c7bcc"

def unpack_pages(rank, path):
    result = []
    with path.open(encoding="ascii") as stream:
        for line in stream:
            count, text = line.split()
            previous, word = [], int(text, 16)
            for _ in range(int(count)):
                word, keep = divmod(word, 16)
                assert keep <= len(previous)
                row = previous[:keep]
                for _ in range(rank-keep):
                    word, mask = divmod(word, 4096)
                    row.append(mask)
                result.append(row)
                previous = row
            assert word == 0
    return result

def original(rank, lower, upper):
    if rank < 10:
        path = lower / PREFIX / "lower-palette-census/original" / f"rank-{rank}-twelve-color-bank.ndjson"
        return [json.loads(line)[0] for line in path.read_bytes().splitlines()]
    label = "ten" if rank == 10 else "eleven"
    path = upper / PREFIX / "support-twelve-kernel-colorings" / f"rank-{label}/sources-and-complete-checker-receipts.zip"
    with ZipFile(BytesIO(path.read_bytes())) as archive:
        names = [name for name in archive.namelist() if Path(name).name == "models.txt"]
        assert len(names) == 1
        return [list(map(int, values.split())) for values in archive.read(names[0]).splitlines()]

def normalized(geometries):
    return Counter(tuple(sorted(g)) for g in geometries)

def audit(large, word):
    blocks = sorted(large)
    all_pairs = [(1 << high) | (1 << low) for high in range(13) for low in range(high)]
    blocks += [p for p in all_pairs if not any(p & m == p for m in large)]
    assert len(set(blocks)) == len(blocks)
    assert all(sum((p & m) == p for m in blocks) == 1 for p in all_pairs)
    colors, conflicts = [], 0
    for mask in blocks:
        word, color = divmod(word, 16)
        assert color < 12
        for previous, value in zip(blocks, colors):
            if mask & previous:
                conflicts += 1
                assert color != value
        colors.append(color)
    assert word == 0 and colors[-12:] == list(range(12))
    return len(blocks), conflicts

def main():
    lower, upper, dest = (Path(path).resolve() for path in sys.argv[1:])
    for directory, revision in [(lower, LOWER), (upper, UPPER)]:
        assert subprocess.check_output(["git", "-C", str(directory), "rev-parse", "HEAD"], text=True).strip() == revision
    dest.mkdir(parents=True, exist_ok=True)
    report = {}
    for rank in range(6, 12):
        rows = original(rank, lower, upper)
        packet = HERE / "packets" / f"rank-{rank}.hex"
        packed = EXPECTED["packets"][str(rank)]
        assert sha256(packet.read_bytes()).hexdigest() == packed["sha256"]
        exact = normalized(rows)
        assert all(count == 1 for count in exact.values())
        assert normalized(unpack_pages(rank, packet)) == exact
        material = "".join(json.dumps(row) + "\n" for row in rows).encode()
        run = subprocess.run(["node", str(HERE / "generate.mjs")], input=material, capture_output=True, check=True)
        assert not run.stderr
        colors = [json.loads(line) for line in run.stdout.splitlines()]
        assert len(rows) == len(colors)
        second, digits, pairs = [], 0, 0
        codes = sha256()
        for i, (row, (multiplier, code)) in enumerate(zip(rows, colors)):
            assert multiplier in (1, 7)
            if multiplier == 7: second.append(i)
            codes.update((code + "\n").encode("ascii"))
            assigned, comparisons = audit(row, int(code))
            digits += assigned
            pairs += comparisons
        actual = {"models": len(rows), "first": len(rows)-len(second), "second": len(second),
                  "assignments": digits, "intersections": pairs, "code_sha256": codes.hexdigest(),
                  "second_model_indices": second}
        assert actual == EXPECTED["ranks"][str(rank)], rank
        report[str(rank)] = actual
        print(rank, len(rows), digits, pairs, flush=True)
    (dest / "numerical-replay.json").write_text(json.dumps(report, indent=2) + "\n")

if __name__ == "__main__":
    main()
