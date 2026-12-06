"""Enumerate finite-population light cones of a Rule 30 center alternating from 1."""
import argparse
import json


def next_row(bits):
    return (bits << 1) ^ (bits | (bits >> 1))


def center(bits, h):
    for _ in range(h):
        bits = next_row(bits)
    return (bits >> h) & 1


def audit(budget, cutoff):
    # The low bit of a window is its westernmost cell.
    seeds = [(1, 0)]
    counts = []
    for h in range(1, cutoff + 1):
        after = []
        for bits, mass in seeds:
            for pair in range(4):
                new_mass = mass + pair.bit_count()
                if new_mass > budget:
                    continue
                child = (bits << 1) | (pair & 1) | ((pair >> 1) << (2 * h))
                if center(child, h) == int(h % 2 == 0):
                    after.append((child, new_mass))
        counts.append(len(after))
        if not after:
            last, mass = seeds[0]
            sites = [i - (h - 1) for i in range(2 * h - 1) if (last >> i) & 1]
            return {"exterior_population": budget, "first_empty_h": h, "counts": counts,
                    "previous_witness_sites": sites, "previous_exterior_population": mass}
        seeds = after
    raise RuntimeError(f"exhausted search depth {cutoff} with {len(seeds)} survivors")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("budgets", type=int, nargs="+")
    parser.add_argument("--max-depth", type=int, default=250)
    args = parser.parse_args()
    print(json.dumps([audit(budget, args.max_depth) for budget in args.budgets], indent=2))
