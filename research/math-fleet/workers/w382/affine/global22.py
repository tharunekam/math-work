"""Select reusable geometric suffix certificates across the entire population-22 catalogue."""
from array import array
from bisect import bisect_left
from collections import Counter
import gzip
import hashlib
import heapq
import io
import json
import os
from pathlib import Path
import struct
import subprocess
import sys
import time
import zipfile

from suffix_anchors import footprint, valid

HERE = Path(__file__).resolve().parent
CATALOGUE = "cf25d3078d127dd9d089da067b4fa8ea7e65aacd9eed8bb18eb7717f230101f0"
SOURCE = "847bc29969b87a7da8c236b1f480fda0324b60d5"
FORMAL_SAMPLE = "171cdbb69c738b485cc44f884fbf7ccbdad345c30fad2c5955f1b4fdb5e15242"


def sha(data):
    return hashlib.sha256(data).hexdigest()


def measure(node):
    if node[0] == "l":
        return 1, len(node[2])
    left, right = measure(node[2]), measure(node[3])
    return left[0] + right[0], left[1] + right[1]


def incidence(words):
    size = (len(words) + 7) // 8
    packed = [bytearray(size) for _ in range(45)]
    for ordinal, word in enumerate(words):
        offset, bit = divmod(ordinal, 8)
        while word:
            least = word & -word
            packed[least.bit_length() - 1][offset] |= 1 << bit
            word -= least
    return [int.from_bytes(data, "little") for data in packed]


def original_lane(ref, work, words, candidates):
    index = ref["lane"]
    raw = subprocess.check_output(["gh", "api",
        f"repos/{os.environ['GITHUB_REPOSITORY']}/actions/artifacts/{ref['id']}/zip"])
    assert sha(raw) == ref["zip_sha256"] and len(raw) == ref["zip_bytes"]
    with zipfile.ZipFile(io.BytesIO(raw)) as archive:
        files = {Path(path).name: path for path in archive.namelist() if not path.endswith("/")}
        receipt = json.loads(archive.read(files[f"receipt-{index:03}.json"]))
        proof = archive.read(files[f"certificates-{index:03}.jsonl.gz"])
    assert receipt["worker"] == SOURCE and receipt["lane"] == index and receipt["lanes"] == 7
    assert receipt["source_catalogue_sha256"] == CATALOGUE and receipt["suffix_bound"] == 18
    assert receipt["first"] == ref["first"] and receipt["stop"] == ref["stop"]
    assert receipt["covered"] == receipt["domain"] == ref["stop"]-ref["first"] and not receipt["uncovered"]
    assert sha(proof) == receipt["sha256"] and len(proof) == receipt["bytes"]
    path = work / f"source-{index}.gz"
    path.write_bytes(proof)
    trees = anchors = 0
    with gzip.open(path, "rt", encoding="utf-8") as stream:
        for serial, line in enumerate(stream):
            block, source, pool, tree = json.loads(line)
            start, stop = block * 512, min((block + 1) * 512, ref["stop"])
            assert ref["first"] <= start < stop <= ref["stop"]
            pos = bisect_left(words, source, start, stop)
            assert pos < stop and words[pos] == source and pool
            leaves, terms = measure(tree)
            for anchor in pool:
                assert anchor & source == anchor
                value = (leaves, terms, index, serial)
                if anchor not in candidates or value < candidates[anchor]:
                    candidates[anchor] = value
            trees += 1
            anchors += len(pool)
    assert trees == receipt["generation"]["trees"] and anchors == receipt["generation"]["anchors"]
    return receipt


def choose(words, originals, candidates):
    columns = incidence(words)
    count = len(words)
    all_words = (1 << count) - 1
    remaining = all_words
    rarest = sorted(range(45), key=lambda i: columns[i].bit_count())
    assignments = array("I", [0xffffffff]) * count
    selected = []

    def hit(anchor, domain):
        for site in rarest:
            if (anchor >> site) & 1:
                domain &= columns[site]
                if not domain:
                    break
        return domain

    def take(anchor, members, location):
        nonlocal remaining
        assert members and members & remaining == members
        index = len(selected)
        selected.append((anchor, location, members.bit_count()))
        remaining ^= members
        while members:
            least = members & -members
            position = least.bit_length() - 1
            assert assignments[position] == 0xffffffff and words[position] & anchor == anchor
            assignments[position] = index
            members -= least

    for i, row in enumerate(originals):
        anchor = row["anchor"]
        matches = hit(anchor, remaining)
        if matches:
            take(anchor, matches, (-1, i))
    pretrained_count = len(selected)
    already_formal = count - remaining.bit_count()
    assert already_formal == 1688
    # Cached gains are upper bounds because the uncovered domain only shrinks.
    # Ties prefer cheaper original proofs and then the representative anchor.
    heap = []
    for anchor, (leaves, terms, _, _) in candidates.items():
        gain = hit(anchor, remaining).bit_count()
        if gain:
            heap.append((-gain, leaves, terms, anchor))
    heapq.heapify(heap)
    while remaining:
        negative, leaves, terms, anchor = heapq.heappop(heap)
        members = hit(anchor, remaining)
        gain = members.bit_count()
        if not gain:
            continue
        if gain < -negative:
            heapq.heappush(heap, (-gain, leaves, terms, anchor))
            continue
        take(anchor, members, candidates[anchor][2:])
    assert len(assignments) == count and all(i < len(selected) for i in assignments)
    return selected, assignments, pretrained_count


def publish(work, out, originals, selected, assignments, words):
    requests = {}
    for order, (anchor, (lane, line), gain) in enumerate(selected):
        requests.setdefault((lane, line), []).append((order, anchor, gain))
    result = {}
    def add(lane, line, source, tree):
        wanted = requests.pop((lane, line))
        conditions = footprint(tree, 18)
        for index, anchor, gain in wanted:
            assert anchor & source == anchor and valid(anchor, conditions)
            result[index] = {"index": index, "anchor": anchor, "claimed": gain, "source": source}
        return [lane, line, source, [row[1] for row in wanted], tree]

    with (out / "global22-trees.jsonl.gz").open("wb") as file, gzip.GzipFile(
            fileobj=file, mode="wb", mtime=0, filename="", compresslevel=5) as packed:
        def emit(record):
            packed.write((json.dumps(record, separators=(",", ":")) + "\n").encode())
        for index, row in enumerate(originals):
            if (-1, index) in requests:
                emit(add(-1, index, row["source"], row["tree"]))
        for lane in range(7):
            with gzip.open(work / f"source-{lane}.gz", "rt", encoding="utf-8") as stream:
                for row, line in enumerate(stream):
                    if (lane, row) in requests:
                        _, source, _, tree = json.loads(line)
                        emit(add(lane, row, source, tree))
    assert not requests and len(result) == len(selected)
    index_rows = [result[index] for index in range(len(result))]
    actual = Counter(assignments)
    for i, data in enumerate(index_rows):
        assert data["index"] == i and data["claimed"] == actual[i]
    for word, i in zip(words, assignments, strict=True):
        assert word & index_rows[i]["anchor"] == index_rows[i]["anchor"]
    with (out / "global22-anchors.jsonl").open("w", encoding="utf-8", newline="\n") as stream:
        for row in index_rows:
            stream.write(json.dumps(row, separators=(",", ":")) + "\n")
    if sys.byteorder != "little":
        assignments.byteswap()
    assert assignments.itemsize == 4
    (out / "global22-assignment.u32le").write_bytes(assignments.tobytes())


def main(work, out):
    started = time.monotonic()
    work.mkdir(exist_ok=True, parents=True)
    out.mkdir(exist_ok=True, parents=True)
    raw = (HERE.parent / "census/population22.u64le").read_bytes()
    assert sha(raw) == CATALOGUE and len(raw) == 265779*8
    words = [word for word, in struct.iter_unpack("<Q", raw)]
    assert all(a < b for a, b in zip(words, words[1:]))
    assert all(w < 2**45 and w.bit_count() == 22 for w in words)
    sample = (HERE / "sparse22-sample.jsonl.gz").read_bytes()
    assert sha(sample) == FORMAL_SAMPLE
    originals = [json.loads(line) for line in gzip.decompress(sample).splitlines()]
    assert len(originals) == 33
    refs = json.loads((HERE / "global22-inputs.json").read_bytes())["lanes"]
    assert len(refs) == 7 and refs[0]["first"] == 0 and refs[-1]["stop"] == len(words)
    assert all(a["stop"] == b["first"] for a, b in zip(refs, refs[1:]))
    candidates = {}
    records = [original_lane(ref, work, words, candidates) for ref in refs]
    print("Verified original lanes", len(records), "distinct anchors", len(candidates), flush=True)
    selected, assignment, formal = choose(words, originals, candidates)
    publish(work, out, originals, selected, assignment, words)
    files = {p.name: {"bytes": p.stat().st_size, "sha256": sha(p.read_bytes())} for p in sorted(out.glob("global22-*"))}
    summary = {"worker": os.environ["GITHUB_SHA"], "run": os.environ["GITHUB_RUN_ID"],
        "catalogue_sha256": CATALOGUE, "original_run": 47552406752, "original_source": SOURCE,
        "original_tree_count": sum(r["generation"]["trees"] for r in records),
        "original_local_anchors": sum(r["generation"]["anchors"] for r in records),
        "distinct_anchors": len(candidates), "global_anchors": len(selected),
        "distinct_global_trees": len({location for _, location, _ in selected}),
        "previously_kernel_checked_anchors": formal, "previously_checked_profiles": 1688,
        "total_covered": len(words), "suffix_bound": 18, "files": files,
        "lane_receipts": records, "seconds": time.monotonic() - started,
        "exit_status": 0, "new_global_lean_coverage": False}
    (out / "global22-receipt.json").write_text(json.dumps(summary, indent=2) + "\n")
    print(json.dumps({k:v for k,v in summary.items() if k != "lane_receipts"}), flush=True)

if __name__ == "__main__":
    main(*(Path(p).resolve() for p in sys.argv[1:]))
