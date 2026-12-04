"""Hash packed candidates, audit each family's shifts, and check cutoff exceptions."""
import argparse
import hashlib
import json
import math
from pathlib import Path

import numpy as np

from exact_small_candidate import count


FAMILIES = ("interval-61-a", "interval-61-b", "interval-61-coupled30",
            "interval-alt-1-8-7", "interval-alt-1-8-52",
            "interval-alt-1-23-38", "interval-alt-2-3-7")


def fibonacci_pair(index):
    if not index:
        return 0, 1
    a, b = fibonacci_pair(index // 2)
    even = a * (2*b - a)
    odd = a*a + b*b
    return (odd, even + odd) if index % 2 else (even, odd)


def offsets(upper):
    fib = [fibonacci_pair(s)[0] for s in range(2, 110)]
    cats = [math.comb(2*t, t) // (t+1) for t in range(1, 70)]
    assert fib[-1] > upper and cats[-1] > upper
    return sorted({f+c for f in fib for c in cats if f+c <= upper-3})


def digest(data):
    return hashlib.sha256(data).hexdigest()


def main(directory):
    lower, upper = 2**61, 2**62
    shifts = offsets(upper)
    groups = []
    summaries = []
    all_exceptions = {}
    for label in FAMILIES:
        record = json.loads((directory / (label + ".json")).read_text())
        core = {int(k): v for k, v in record["core"].items()}
        packed = (directory / (label + ".bin")).read_bytes()
        ns = np.frombuffer(packed, dtype="<u8")
        assert len(ns) == len(np.unique(ns))
        assert len(ns) == record.get("actual_targets", record.get("actual_interval_representatives"))
        assert np.all((lower <= ns) & (ns < upper))
        for p, r in core.items():
            assert np.all(ns % p == r)
        for key, allowed in record.get("additional_allowed_residues", {}).items():
            assert np.all(np.isin(ns % int(key), allowed))
        eligible = [z for z in shifts if all(z % p != r for p, r in core.items())]
        shift_bytes = (directory / (label + ".shifts")).read_bytes()
        assert eligible == [int(x) for x in shift_bytes.splitlines()]
        low_bytes = (directory / (label + "-cut8.tsv")).read_bytes()
        below = {}
        for line in low_bytes.splitlines()[1:]:
            n, screened = map(int, line.split())
            assert n not in below and np.any(ns == n)
            exact = count(n)
            assert screened <= exact["a(n)"]
            below[n] = exact["a(n)"]
            all_exceptions[n] = exact["a(n)"]
        sample_n = [int(ns[i]) for i in (0, len(ns)//2, len(ns)-1)]
        sample_counts = [count(n)["a(n)"] for n in sample_n]
        assert all(actual >= below.get(n, 8) for n, actual in zip(sample_n, sample_counts))
        groups.append(ns)
        summaries.append({"family": label, "members": len(ns), "candidate_stream_sha256": digest(packed),
                          "shift_stream_sha256": digest(shift_bytes), "cutoff8_log_sha256": digest(low_bytes),
                          "fully_recounted_below_cutoff": below,
                          "independent_samples_n_and_a": list(zip(sample_n, sample_counts))})
    union = np.unique(np.concatenate(groups))
    histogram = {str(j): sum(a == j for a in all_exceptions.values()) for j in range(8)}
    histogram["at_least_8"] = len(union) - sum(histogram.values())
    return {"lower_inclusive": lower, "upper_exclusive": upper, "distinct_n": len(union),
            "sorted_union_little_endian_u64_sha256": digest(union.astype("<u8").tobytes()),
            "registered_a_histogram_clamped_at_8": histogram, "runs": summaries}


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("directory", type=Path)
    ap.add_argument("output", type=Path)
    args = ap.parse_args()
    receipt = main(args.directory)
    args.output.write_text(json.dumps(receipt, indent=2) + "\n")
    print(receipt["distinct_n"], receipt["registered_a_histogram_clamped_at_8"])
