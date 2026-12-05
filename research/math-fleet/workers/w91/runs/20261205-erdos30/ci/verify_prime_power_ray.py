"""Check the exact recurrence and exponent endpoints used by PrimePowerRayDrops."""
import argparse
import json
from math import isqrt


def simulate(base, exponent):
    # The smallest possible sizes of a sequence with no loss of base-1 marks.
    root = base ** exponent
    size = root + 1
    before_endpoint = []
    for step in range(exponent + 2):
        before_endpoint.append(size <= root + isqrt(root) + 1)
        root *= base
        size = base * size - (base - 2)
    side = base ** (exponent + 1)
    assert root == side ** 2
    assert size >= root + side + 2
    # For b>=3 the scalar upper bound alone permits stopping one exponent sooner.
    if base >= 3:
        assert all(before_endpoint)
    return size - (root + side + 1)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-base", type=int, default=128)
    parser.add_argument("--max-exponent", type=int, default=48)
    args = parser.parse_args()
    if args.max_base < 2 or args.max_exponent < 1:
        parser.error("a base of at least two and a positive exponent are required")
    margins = [simulate(base, exponent)
               for base in range(2, args.max_base + 1)
               for exponent in range(1, args.max_exponent + 1)]
    print(json.dumps({"checked_pairs": len(margins), "minimum_contradiction_margin": min(margins),
                      "maximum_base": args.max_base, "maximum_exponent": args.max_exponent,
                      "integer_recurrence": "b*f(n)-(b-2)",
                      "strict_drop_indices": "[a, 2*a+1]",
                      "scope": "scalar recurrence and finite arithmetic, independent of Lean"},
                     indent=2))


if __name__ == "__main__":
    main()
