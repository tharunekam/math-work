"""Check every original mask and code, including the ordered rank-nine parent stream."""
from hashlib import sha1, sha256
import gzip
import json
from pathlib import Path
import sys

def check_rank(folder, rank):
    actual = json.loads((folder / "summary.json").read_bytes())
    word_bytes = (folder / "palette-witnesses.bin").read_bytes()
    table = [json.loads(line) for line in (folder/"twelve-color-bank.ndjson").read_bytes().splitlines()]
    # Each point has its own set of colors; the implementation never builds the line graph.
    assignments = 0
    for rows, raw in table:
        blocks = list(rows)
        for hi in range(13):
            for lo in range(hi):
                if not any((m >> hi) & 1 and (m >> lo) & 1 for m in rows):
                    blocks.append(2**hi + 2**lo)
        used = [set() for _ in range(13)]
        code = int(raw)
        for mask in blocks:
            code, color = divmod(code, 16)
            assert color < 12
            for vertex in range(13):
                if mask & 2**vertex:
                    assert color not in used[vertex]
                    used[vertex].add(color)
        assert code == 0
        assignments += len(blocks)
    seen = set()
    counts = [0, 0, 0]
    sentinel = 2**39
    length = 0
    with (folder / "models.ndjson").open("rb") as models:
        for i, line in enumerate(models):
            rows = json.loads(line)
            assert len(rows) == rank and len(set(rows)) == rank
            union = 0
            loss = 0
            for j, row in enumerate(rows):
                points = row.bit_count()
                assert 0 <= row < 4096 and 3 <= points <= 5
                assert all((row & q).bit_count() <= 1 for q in rows[:j])
                union |= row
                loss += points*(points-1)//2 - 1
            assert loss <= 23
            record = int.from_bytes(word_bytes[5*i:5*i+5], "little")
            if record == sentinel:
                assert union != 4095
                counts[0] += 1
            elif record < sentinel:
                assert union == 4095
                colors = []
                for row in rows:
                    record, color = divmod(record, 8)
                    assert color < 5
                    colors.append(color)
                assert record == 0
                assert all(colors[x] != colors[y] or not (rows[x] & rows[y])
                           for x in range(rank) for y in range(x))
                counts[1] += 1
            else:
                index = record - sentinel - 1
                assert index not in seen and rows == table[index][0] and union == 4095
                seen.add(index)
                counts[2] += 1
            length += 1
    assert seen == set(range(len(table))) and length*5 == len(word_bytes)
    assert counts == [actual[n] for n in ("smaller_support","five_colorable","twelve_color_tables")]
    assert (length, assignments) == (actual["models"], actual["block_assignments"])
    print(rank, length, counts, assignments, "validated", flush=True)

def check_parents(rank_nine, ten, scratch):
    manifest = json.loads((ten/"streams/manifest.json").read_bytes())["parents.ndjson.gz"]
    packed = scratch/"rank-ten-parents.gz"
    with packed.open("wb") as output:
        for spec in manifest["parts"]:
            data = (ten/"streams"/spec["name"]).read_bytes()
            assert len(data) == spec["size"] and sha256(data).hexdigest() == spec["sha256"]
            assert sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest() == spec["git"]
            output.write(data)
    assert packed.stat().st_size == manifest["size"] and sha256(packed.read_bytes()).hexdigest() == manifest["sha256"]
    count = 0
    original_digest = sha256()
    with gzip.open(packed, "rb") as parents, (rank_nine/"models.ndjson").open("rb") as models:
        for row in parents:
            original_digest.update(row)
            parent, edges = json.loads(row)
            assert parent == json.loads(next(models)), count
            count += 1
        assert not models.read(1)
    assert count == 156964 and original_digest.hexdigest() == "4599ce44c27e62c4b38a6472425d68db6ed55c59a80d17b47a60395ed7c43e95"
    print("All 156964 rank-nine rows match the original authenticated ten-line parent stream in order.", flush=True)

if __name__ == "__main__":
    inputs, ten = map(Path,sys.argv[1:])
    for rank in range(6,10):
        check_rank(inputs/("rank-"+str(rank)),rank)
    check_parents(inputs/"rank-9",ten,inputs)
