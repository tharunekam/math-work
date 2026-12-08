"""Replay the two factor-tree roots for the registered step forcing 127."""

import argparse
import gzip
import json
import math
import sys
from collections import Counter
from functools import cache
from pathlib import Path


ROOTS = {
    "no107": ((3, 3, 3, 3, 31, 47), 20, 191),
    "with107": ((3, 31, 47, 107), 22, 281),
}
W20_DIRECTORY = "research/math-fleet/workers/w20/runs/20261204-erdos1052-force383/certificate"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root", choices=ROOTS)
    parser.add_argument("w20_checkout", type=Path, help="math-work at 0d80531ab925f2e98ed29b8a102865edff64a1df")
    parser.add_argument("output_directory", type=Path)
    args = parser.parse_args()
    sys.path.insert(0, str((args.w20_checkout / W20_DIRECTORY).resolve()))
    from generate_compact_plan import S, ceildiv, floor, rounded_charge, rounded_pure
    from generate_subtrees import HUGE, composite, divisors, remove_cost

    @cache
    def distinct_divisors(tokens):
        return tuple(dict.fromkeys(divisors(tokens)))

    def product_bound_closes(tokens, lower, numerator, denominator):
        weights = {
            d: rounded_charge(floor(d, lower))
            for d in distinct_divisors(tokens) if d != 1
        }

        @cache
        def best(remaining):
            if not remaining:
                return S
            first, rest = remaining[0], remaining[1:]
            # A partition either omits the first token or puts it in one block.
            largest = best(rest)
            for divisor in distinct_divisors(rest):
                product = weights[first * divisor] * best(remove_cost(divisor, rest))
                largest = max(largest, ceildiv(product, S))
            return largest

        upper = ceildiv(best(tokens) * rounded_pure(lower), S)
        return upper * denominator < numerator * S

    stats = Counter()
    unclosed = []
    nodes = {}

    def visit(state, path):
        tokens, exponent, lower = state
        token_product = math.prod(tokens)
        numerator = 9 * token_product * HUGE * (HUGE - 1)
        denominator = 2**exponent * (HUGE + 1)**2
        stats["nodes"] += 1
        if numerator <= denominator:
            unclosed.append([path, state, "need<=1"])
            return
        if product_bound_closes(tokens, lower, numerator, denominator):
            stats["pruned"] += 1
            nodes[path] = None
            return

        width_bound = 2 * len(tokens) + 4
        upper = width_bound * denominator // (numerator - denominator) + width_bound
        if upper >= 2**60 - 1:
            unclosed.append([path, state, "cutoff>=2^60"])
            return

        choices = []
        for divisor in distinct_divisors(tokens):
            jump = max(1, (lower // divisor).bit_length())
            while divisor * 2**jump - 1 < lower:
                jump += 1
            candidate = divisor * 2**jump - 1
            while candidate <= upper:
                if not composite(candidate) and 2**(exponent + jump) * divisor < 9 * token_product * candidate:
                    new_tokens = (candidate,) + remove_cost(divisor, tokens)
                    choices.append((candidate, (new_tokens, exponent + jump, candidate + 1)))
                jump += 1
                candidate = divisor * 2**jump - 1

        nodes[path] = [candidate for candidate, _ in choices]
        stats["split"] += 1
        stats["width"] = max(stats["width"], len(choices))
        stats["depth"] = max(stats["depth"], len(path))
        stats["max_r"] = max([stats["max_r"]] + nodes[path])
        for candidate, child in choices:
            visit(child, path + (candidate,))

    visit(ROOTS[args.root], ())
    report = {
        "root": args.root,
        "state": ROOTS[args.root],
        "stats": stats,
        "open": unclosed,
        "nodes": list(nodes.items()),
    }
    args.output_directory.mkdir(parents=True, exist_ok=True)
    output = args.output_directory / (args.root + ".json.gz")
    encoded = json.dumps(report, separators=(",", ":")).encode()
    output.write_bytes(gzip.compress(encoded, mtime=0))
    print(args.root, dict(stats), "open", len(unclosed))
    if unclosed:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
