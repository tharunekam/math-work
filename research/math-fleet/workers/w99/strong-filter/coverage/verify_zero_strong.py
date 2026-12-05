"""Recompute Strong guard and empty-child branch checks for two archived next-11 slices.

Usage:
    python verify_zero_strong.py EVIDENCE W43_GENERATOR OUTPUT 38393
    python verify_zero_strong.py EVIDENCE W43_GENERATOR OUTPUT 590550

EVIDENCE is the directory containing the archived read_next11_slice.py,
older-consensus-42.json.gz, and region-cache directory.
W43_GENERATOR is the original W43 generator directory at commit 95984cf1.
"""
import argparse
import gzip
import hashlib
import json
import math
from pathlib import Path
import sys


def parse_args():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("evidence", type=Path)
    parser.add_argument("w43_generator", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("root", type=int, choices=[38393, 590550])
    parser.add_argument("--all", action="store_true", help="include internal states")
    return parser.parse_args()


def strong_bound(candidates, anchors, product, successors, capacity, lower, window):
    """Bounds use the least candidate of each class, or the common window end."""
    weights = [
        min((p for p in candidates if (p + 1) % anchor == 0), default=window)
        for anchor in anchors
    ]
    unanchored = [p for p in candidates if all((p + 1) % q for q in anchors)]
    three = min((p for p in unanchored if (p + 1) % 3 == 0), default=window)
    two = min((p for p in unanchored if (p + 1) % 3), default=window)
    numerator = math.prod(w + 1 for w in weights) * (2 * (three + 1)) ** capacity
    denominator = math.prod(w - 1 for w in weights) * (2 * three - 1) ** capacity
    lhs = (2**256 + 1) * 2188 * successors * numerator * 3 * (two + 1)
    rhs = 2 * 2**256 * 2187 * product * denominator * (3 * two - 5)
    return 5 <= lower <= window and lhs < rhs


def classify(models, x, n, u, v):
    zero, production = models
    successors, product, anchors, available = zero.params(x)
    capacity = max(0, available - int(not any(zero.seed(p) for p in x)))

    def roots(lower, upper):
        raw = zero.range_candidates(x, anchors, successors, lower, upper)
        known = {q for q in x if lower <= q}
        return [[p for p in raw if not model.skip(p, known, successors, product)]
                for model in models]

    zero_roots, actual_roots = roots(u, v)
    def guard(candidates):
        return strong_bound(candidates, anchors, product, successors, capacity, u, v)

    zero_guard, actual_guard = guard(zero_roots), guard(actual_roots)
    zero_branch, actual_branch = ([], []) if n == u else roots(n, u)
    assert not zero_guard or actual_guard
    assert zero_branch or not actual_branch
    return (int(zero_guard) + 2 * int(actual_guard) + 4 * int(not zero_branch)
            + 8 * int(not actual_branch) + 16 * int(n == u))


def main():
    args = parse_args()
    sys.path[:0] = [str(args.evidence.resolve()), str(args.w43_generator.resolve())]
    from read_next11_slice import load
    from sharp_model_base import Search

    class HighSeven(Search):
        def seed(self, p):
            return p % 3 == 2 and p % (2**21) == 1

    arithmetic = (args.w43_generator / "SevenArith.snapshot.lean").read_text()
    models = [HighSeven("high", 0, arithmetic, enhanced=False, fermat=screen)
              for screen in [False, True]]
    with gzip.open(args.evidence / "older-consensus-42.json.gz", "rt") as source:
        scope = json.load(source)["scopes"][str(args.root)]
    cuts = {point["id"] for point in scope["first_prefixes"]}
    expected = scope["stats"]
    excluded_depth = None
    residual = leaves = processed = 0
    histogram = [0] * 32
    args.output.mkdir(parents=True, exist_ok=True)
    base = args.output / f"{'all' if args.all else 'leaves'}-{args.root}"
    digest = hashlib.sha256()
    with base.with_suffix(".tsv").open("wb") as out:
        for index, x, n, u, v, _, children in load(args.root):
            if excluded_depth is not None and len(x) <= excluded_depth:
                excluded_depth = None
            if index in cuts:
                excluded_depth = len(x)
            if excluded_depth is not None:
                continue
            residual += 1
            leaves += int(not children)
            if children and not args.all:
                continue
            flags = classify(models, x, n, u, v)
            line = f"{index} {flags}\n".encode("ascii")
            out.write(line)
            digest.update(line)
            histogram[flags] += 1
            processed += 1
    assert residual == expected["remaining_states"]
    assert leaves == expected["remaining_leaves"]
    summary = dict(root=args.root, residual=residual, leaves=leaves, processed=processed,
                   hist=histogram, rows_sha256=digest.hexdigest())
    base.with_suffix(".json").write_text(json.dumps(summary, indent=2) + "\n")
    print(json.dumps(summary), flush=True)


if __name__ == "__main__":
    main()
