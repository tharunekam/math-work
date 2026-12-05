"""Generalize each original physical suffix tree by deleting fixed positive prefix sites."""
import argparse
import gzip
import hashlib
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "erasures"))
from verify import all_rows, verify_tree


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def verified(tree, prefix, bound, rows):
    try:
        verify_tree(tree, prefix, bound, rows)
        return True
    except AssertionError:
        return False


def certify(directory):
    geometry = all_rows()
    source = HERE.parent / "erasures" / "spread21"
    expected = json.loads((source / "receipt.json").read_bytes())
    tape = gzip.decompress((source / "physical-trees.jsonl.gz").read_bytes())
    words = (source / "source-masks.txt").read_bytes()
    assert digest(tape) == expected["trace_sha256"]
    assert digest(words) == expected["words_sha256"]
    profiles = list(map(int, words.splitlines()))
    records = [json.loads(line) for line in tape.splitlines()]
    assert len(set(profiles)) == len(profiles) == 1011
    assert profiles == [p for p, _ in records]
    anchors = []
    histogram = {}
    for index, (prefix, tree) in enumerate(records):
        assert prefix.bit_count() == 21
        verify_tree(tree, prefix, 19, geometry)
        bits = [1 << j for j in range(45) if (prefix >> j) & 1]
        candidates = []
        for order in (bits, bits[::-1]):
            anchor = prefix
            for bit in order:
                smaller = anchor ^ bit
                if verified(tree, smaller, 19, geometry):
                    anchor = smaller
            verify_tree(tree, anchor, 19, geometry)
            assert anchor & prefix == anchor
            candidates.append(anchor)
        anchor = min(candidates, key=lambda a: (a.bit_count(), a))
        histogram[anchor.bit_count()] = histogram.get(anchor.bit_count(), 0) + 1
        anchors.append({"source_index": index, "prefix": prefix, "anchor": anchor,
                        "physical_tree_source": expected["trace_sha256"]})
    counts = [sum(m & q["anchor"] == q["anchor"] for m in profiles) for q in anchors]
    receipt = {
        "source_trace_sha256": expected["trace_sha256"],
        "source_words_sha256": expected["words_sha256"],
        "prefix_size": 45, "successor_size": 45, "successor_bound": 19,
        "original_profiles": len(anchors), "distinct_anchors": len({r["anchor"] for r in anchors}),
        "anchor_size_histogram": histogram, "partial_census": len(profiles),
        "sample_matches_per_anchor": counts, "covered_sample": len(profiles),
        "stock_lean": False,
    }
    directory.mkdir(parents=True, exist_ok=True)
    (directory / "positive-cores.json").write_text(json.dumps(anchors, separators=(",", ":")) + "\n")
    (directory / "progress.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps({k:v for k,v in receipt.items() if k != "sample_matches_per_anchor"}))


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("output", type=Path)
    certify(parser.parse_args().output)
