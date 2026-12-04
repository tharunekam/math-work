"""Finite regression of the exact K/E adapter, independent of SMT and Lean.

This computation checks the encoding against explicitly sorted digit words.
It is research evidence only and does not prove an unbounded theorem.
"""

from hashlib import sha256
from pathlib import Path
import json
import random
import time


def compositions(total, length):
    if length == 1:
        yield [total]
        return
    for first in range(total + 1):
        for rest in compositions(total - first, length - 1):
            yield [first] + rest


def compare(histogram):
    word = [digit for digit, count in enumerate(histogram) for _ in range(count)]
    gaps = [high - low for low, high in zip(word, reversed(word)) if low < high]
    reference = [gaps.count(digit) for digit in range(11)]
    width = sum(histogram)
    prefix = [0]
    for count in histogram:
        prefix.append(prefix[-1] + count)
    threshold = [
        max([0] + [min(prefix[j + 1], width - prefix[j + d]) for j in range(10 - d)])
        if d < 10 else 0
        for d in range(12)
    ]
    differences = [0] + [max(0, threshold[d] - threshold[d + 1]) for d in range(1, 11)]
    if differences != reference:
        return {"histogram": histogram, "K": threshold, "E": differences, "reference": reference}
    return None


def main():
    started = time.monotonic()
    checked = 0
    failures = []
    rng = random.Random(164735)
    samples = (h for width in range(9) for h in compositions(width, 10))
    for histogram in samples:
        checked += 1
        failure = compare(histogram)
        if failure is not None:
            failures.append(failure)
    for _ in range(3000):
        checked += 1
        failure = compare([rng.randrange(101) for _ in range(10)])
        if failure is not None:
            failures.append(failure)
    report = {
        "purpose": "Independent exact threshold K/E comparison against sorted strict digit pairs",
        "finite_histograms_width_at_most": 8,
        "large_random_histograms": 3000,
        "random_count_upper_bound": 100,
        "seed": 164735,
        "histograms_checked": checked,
        "failures": failures,
        "all_match": not failures,
        "elapsed_seconds": round(time.monotonic() - started, 3),
        "official_checked": False,
        "unbounded_theorem_proved": False,
        "formal_adapter_pending": True,
        "script_sha256": sha256(Path(__file__).read_bytes()).hexdigest(),
        "method": "Reference constructs sorted words and counts positive mirrored gaps; model uses prefix/suffix maxima and truncated consecutive differences.",
    }
    Path(__file__).with_name("exact-threshold-independent-regression.json").write_text(
        json.dumps(report, indent=2) + "\n"
    )
    print(json.dumps(report))
    if failures:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
