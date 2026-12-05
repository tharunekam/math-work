"""Generate a finite exclusion tree for the single-repeated-prime phantom case.

The mathematical prefix search and phantom-bottom bound originate in Mason
Hargrave's Zenodo 24713536 bundle, specifically proofs/verify-thmC/zsearch.py.
This version uses one rational window and a uniform prefix-tail estimate.
Every rejected candidate has an explicit proper divisor. No primality
oracle is needed to *verify* retained or removed branches.
"""

from __future__ import annotations

import argparse
import json
from functools import cache
from math import isqrt
from pathlib import Path

Z = 167_772_161
SCALE = 10**12
TARGET = 2 * SCALE - 1


def candidate_forms(roots: tuple[int, ...], low: int, high: int):
    """Yield every (x, D) with x+1=2^b*z^j*prod(D), b>=1, D a subset."""
    max_product = (high + 1) // 2

    def subsets(start, product, chosen):
        yield product, chosen
        for pos in range(start, len(roots)):
            new_product = product * roots[pos]
            if new_product > max_product:
                break
            yield from subsets(pos + 1, new_product, chosen + (roots[pos],))

    for product, chosen in subsets(0, 1, ()):
        base = 2 * product
        while base <= high + 1:
            term = base
            while term <= high + 1:
                x = term - 1
                if x > low and x != Z:
                    yield x, chosen
                term *= 2
            base *= Z


@cache
def proper_divisor(n):
    if n % 2 == 0:
        return 2 if n > 2 else None
    for d in range(3, isqrt(n) + 1, 2):
        if n % d == 0:
            return d
    return None


def tail_excludes(num, den, roots, cutoff):
    loss = 12 + 2 * len(roots)
    return (cutoff > loss and 2 * cutoff <= Z**2
            and num * cutoff * SCALE < den * (cutoff - loss) * TARGET)


def generate():
    divisors, nodes = {}, []
    def visit(low, roots, num, den):
        index = len(nodes)
        nodes.append(None)
        if num >= 2 * den:
            nodes[index] = [0, []]
            return index
        if num * SCALE >= den * TARGET:
            raise ValueError(f"Prefix itself lies in the window at {low}")
        cutoff = low
        while not tail_excludes(num, den, roots, cutoff):
            cutoff = max(8, 2 * cutoff)
            if 2 * cutoff > Z**2:
                raise ValueError(f"No permitted finite cutoff at prefix ending at {low}")
        children = []
        for x, used in sorted(candidate_forms(roots, low, cutoff)):
            divisor = proper_divisor(x)
            if divisor is not None:
                divisors[x] = divisor
                continue
            new_roots = tuple(r for r in roots if r not in used) + (x,)
            children.append([x, visit(x, new_roots, num * (x + 1), den * x)])
        nodes[index] = [cutoff, children]
        return index
    visit(2, (), 1, 1)
    return {"z": Z, "scale": SCALE, "nodes": nodes,
            "proper_divisors": sorted(divisors.items())}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    certificate = generate()
    args.output.write_text(json.dumps(certificate, separators=(",", ":")) + "\n")
    print(f"{len(certificate['nodes'])} nodes, {len(certificate['proper_divisors'])} divisor witnesses")
