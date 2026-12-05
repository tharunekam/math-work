"""Check the endpoint counts for the ordinary and binary terminal bounds."""

import argparse
from bisect import bisect_right
from hashlib import sha256
import json
from pathlib import Path

from replay_terminal_sieve import recompute


def read_pairs(path):
    data = path.read_bytes()
    records = data.decode("ascii").splitlines()
    summary = json.loads(records.pop())
    pairs = [tuple(map(int, record.split())) for record in records]
    if pairs != sorted(set(pairs), key=lambda pair: (pair[1], pair[0])):
        raise ValueError("Unordered or duplicate exponent pairs")
    if len(pairs) != summary["terminal_candidates"]:
        raise ValueError("Pair count disagrees with sieve summary")
    return pairs, summary, sha256(data).hexdigest()


def powers_through(base, maximum):
    values = [1]
    while values[-1] * base <= maximum:
        values.append(values[-1] * base)
    return values


def capacities(maximum, pairs, powers):
    """maximum is an upper bound for P+1, with P the largest ordinary prime."""
    log53 = lambda x: bisect_right(powers, x) - 1
    k53 = log53(maximum)
    k2 = (maximum - 2).bit_length() - 1
    rows = [(u, v, (1 << u) * powers[v]) for u, v in pairs
            if (1 << u) * powers[v] <= maximum]
    ordinary = sum(k53 - log53(1 << u) for u, _, _ in rows)
    binary_exponent = sum(k2 - ((terminal - 2).bit_length() - 1) + u
                          for u, _, terminal in rows)
    # A positive binary valuation j forces 26 * 53^(j-1) to divide a.
    # Keeping an allowance of one when a < 26 is also an upper bound.
    binary_supply = 1 + max(0, log53(binary_exponent // 26))
    return {
        "terminals": len(rows),
        "log53_maximum": k53,
        "log2_maximum_minus_two": k2,
        "ordinary_53_supply": ordinary,
        "binary_exponent_upper_bound": binary_exponent,
        "binary_53_supply_upper_bound": binary_supply,
        "total_53_supply_upper_bound": ordinary + binary_supply,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("pairs", type=Path)
    parser.add_argument("--replay", action="store_true",
                        help="recompute the complete ordered pair list independently")
    args = parser.parse_args()
    pairs, summary, digest = read_pairs(args.pairs)
    if summary["bits"] < 2048:
        raise ValueError("The 2048-bit input is needed for these fixed thresholds")
    top = 1 << summary["bits"]
    powers = powers_through(53, top)
    if args.replay:
        independent_pairs = []
        replay = recompute(summary["bits"], summary["trial"], independent_pairs)
        if replay != summary or independent_pairs != pairs:
            raise ValueError("Independent Fermat sieve or pair coordinates disagree")
    before = (1 << 1029) * 53**146
    rows = []
    for name, maximum in [("old_transition_predecessor", before-1),
                          ("old_transition", before),
                          ("strong_endpoint", 53**326-1),
                          ("full_dyadic_envelope", top)]:
        values = capacities(maximum, pairs, powers)
        values["binary_bound_from_factorial"] = values["log53_maximum"] + 1
        values["total_from_factorial"] = (
            values["ordinary_53_supply"] + values["binary_bound_from_factorial"])
        rows.append((name, values))
    result = dict(rows)
    if result["old_transition_predecessor"]["total_from_factorial"] != 262030:
        raise ValueError("Unexpected lower transition")
    if result["old_transition"]["total_from_factorial"] != 262176:
        raise ValueError("Unexpected upper transition")
    expected = {"terminals": 1168, "log53_maximum": 325,
                "log2_maximum_minus_two": 1867, "ordinary_53_supply": 262083,
                "binary_exponent_upper_bound": 1749547, "binary_53_supply_upper_bound": 3,
                "total_53_supply_upper_bound": 262086}
    if any(result["strong_endpoint"][k] != value for k, value in expected.items()):
        raise ValueError("Strong endpoint disagrees with the independent arithmetic")
    print(json.dumps({"pair_file_sha256": digest, "sieve": summary,
                      "independent_pair_replay": args.replay, "endpoints": result}, indent=2))


if __name__ == "__main__":
    main()
