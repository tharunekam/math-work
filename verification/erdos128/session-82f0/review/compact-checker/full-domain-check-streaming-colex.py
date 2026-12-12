"""Check the changed colex decoder against every canonical basis mask.

Reuses the pinned independent whole-frame parser, replacing only its mask
unranking procedure. No source packet, data, or frozen decoder is changed.
"""
from pathlib import Path
from math import comb
import hashlib
import importlib.util
import json
import re
import time

HERE = Path(__file__).resolve().parent
OWNED = HERE.parents[1]
REPO = OWNED.parents[2]
sha = lambda b: hashlib.sha256(b).hexdigest()
CHECKER_PIN = "8c13569a1379b93a2e30f98a29d4c36939c676f936e278945cac2b4ad59f8b33"
CHECKER = HERE / "full-domain-check-streaming.py"
assert sha(CHECKER.read_bytes()) == CHECKER_PIN
spec = importlib.util.spec_from_file_location("streaming_preflight", CHECKER)
stream = importlib.util.module_from_spec(spec)
spec.loader.exec_module(stream)
original_unrank = stream.unrank_mask
counts = {"masks": 0, "recurrence_iterations": 0, "positive_needed_iterations": 0}


def descending(count, rank):
    assert count <= 45 and 0 <= rank < comb(91, count)
    remaining, needed, capacity, mask = rank, count, stream.choose_small(91, count), 0
    counts["masks"] += 1
    for step in range(91):
        counts["recurrence_iterations"] += 1
        if needed:
            counts["positive_needed_iterations"] += 1
            n = 91 - step
            assert capacity == comb(n, needed)
            numerator = capacity * (n - needed)
            assert numerator % n == 0
            below = numerator // n
            if remaining < below:
                capacity = below
            else:
                mask += 2 ** (n - 1)
                remaining -= below
                assert (capacity * needed) % n == 0
                capacity = capacity * needed // n
                needed -= 1
    assert needed == remaining == 0
    return mask


def main():
    started = time.monotonic()
    stream.unrank_mask = descending
    frame = (HERE / "full-domain-numeric-v2.bin").read_bytes()
    assert sha(frame) == stream.FRAME_PIN
    data = (HERE / "full-domain-NumericData.lean").read_bytes()
    blocks = [int(x, 16) for x in re.findall(rb"0x([0-9a-f]+)", data)]
    reader = stream.Stream(len(frame), blocks, frame)
    tree, masks, tree_counts = stream.decode(reader)
    vertex_report_raw = (OWNED / "review/full-2-5-vertices-report.json").read_bytes()
    assert sha(vertex_report_raw) == stream.REPORT_PIN
    expected = [int(x["zero_coefficient_bitmask"]) for x in json.loads(vertex_report_raw)["leaves"]]
    assert masks == expected
    tree_sha = sha(stream.canon(tree))
    assert tree_sha == "92a89f5d54af50161542561a64f340562ebca1cc738a6e0d61944039bc574cb5"
    actual_counts = dict(counts)
    directed = []
    for k in [0, 1, 2, 7, 20, 45]:
        cap = comb(91, k)
        for rank in sorted({0, cap // 2, cap - 1}):
            mask = descending(k, rank)
            assert mask == original_unrank(k, rank)
            positions = [i for i in range(91) if mask >> i & 1]
            assert len(positions) == k
            assert sum(comb(p, i) for i, p in enumerate(positions, 1)) == rank
            directed.append({"count": k, "rank": str(rank)})
    source = REPO / "lemmas/E128Session82f0/Compact/NumericStreamingColex.lean"
    result = {
        "status": "EXACT_STREAMING_COLEX_PREFLIGHT_PASS_NOT_LEAN_ACCEPTANCE",
        "frame_sha256": sha(frame), "numeric_data_sha256": sha(data),
        "vertex_report_sha256": stream.REPORT_PIN,
        "source_sha256": sha(source.read_bytes()),
        "checker_dependency_sha256": CHECKER_PIN,
        "script_sha256": sha(Path(__file__).read_bytes()),
        "all_streamed_bits_equal_immutable_frame": True,
        "all_nonweight_records_sha256": tree_sha,
        "all_1694_zero_masks_exact": True,
        "all_recurrence_divisions_exact_in_canonical_input": True,
        "actual_frame_operation_counts": actual_counts,
        "tree_counts": tree_counts,
        "directed_boundary_rank_cases": directed,
        "final_checktree_still_mandatory": True,
        "lean_compile_kernel_pending": True,
        "measured_kernel_speedup_claimed": False,
        "python_seconds": round(time.monotonic() - started, 6),
    }
    output = HERE / "full-domain-streaming-colex-review.json"
    output.write_bytes((json.dumps(result, sort_keys=True, indent=2) + "\n").encode())
    print(json.dumps({"report_sha256": sha(output.read_bytes()), **result}, indent=2))


if __name__ == "__main__":
    main()
