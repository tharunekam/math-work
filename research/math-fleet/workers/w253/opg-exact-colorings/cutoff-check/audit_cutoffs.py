"""Audit the numerical threshold of W253's stated sufficient triangle criterion."""

import json
import re
from math import prod
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
LEAF = 'opg-exact-colorings-of-graphs.R2.H1.R1.H1.lean'
CANDIDATE = ROOT / 'tight' / 'proofs' / LEAF


def triangle_counts(c, m):
    choices = 0
    witnesses = 0
    for small_size in range(2, (c - 1) // 3 + 1):
        for markers in range((c - 1) // (3 * small_size + 1) + 1):
            remainder = c - 1 - markers
            if remainder % small_size:
                continue
            big_size = remainder // small_size
            layers = big_size // 3
            if layers % 2 == 0:
                layers -= 1
            if layers <= 0 or markers > layers:
                continue
            choices += 1
            extra = big_size - 3 * layers
            if big_size + markers + 1 >= m or small_size * (layers + extra) + markers + 1 >= m:
                continue
            if all((m - 1 - markers) % i for i in range(2, small_size + 1)):
                witnesses += 1
    return choices, witnesses


def gap_counts(source):
    cutoffs = source.split('def smallCut : Nat → Nat', 1)[1].split('| _ =>', 1)[0]
    parameters = [(int(p), int(cutoff)) for p, cutoff in re.findall(r'\| (\d+) => (\d+)', cutoffs)]
    primes = []
    rows = []
    for p, cutoff in parameters:
        stride = prod(primes)
        pairs = [(2*g+u, g+u, g)
                 for g in range(stride, cutoff, stride) if g % p
                 for u in (0, 1, 2) if 2*g+u > 10 and g+u >= 3]
        rows.append(dict(prime=p, cutoff=cutoff, stride=stride, pairs=len(pairs),
                         beyond_512=sum(c > 512 for c, _, _ in pairs),
                         largest_c=max((c for c, _, _ in pairs), default=None),
                         largest_gap=max((g for _, _, g in pairs), default=None)))
        primes.append(p)
    assert len(rows) == 8
    return rows


def audit():
    source = CANDIDATE.read_text()
    literal = source.split('def finiteExceptions : List (Nat × Nat) := [', 1)[1].split(']', 1)[0]
    exceptions = {(int(c), int(m)) for c, m in re.findall(r'\((\d+),\s*(\d+)\)', literal)}
    missing = set()
    pairs = choices = witnesses = 0
    for c in range(11, 842):
        for m in range((c + 1)//2, (c + 2)//2 + 1):
            checked, passes = triangle_counts(c, m)
            pairs += 1
            choices += checked
            witnesses += passes
            if passes == 0:
                missing.add((c, m))
    assert missing == exceptions and len(missing) == 70
    rows = gap_counts(source)
    return dict(pairs_checked=pairs, geometric_parameter_choices=choices,
                witnesses_at_maximum_odd_layer_size=witnesses,
                sufficient_criterion_failures=[list(term) for term in sorted(missing)],
                finite_cutoff_by_prime=rows, total_finite_pairs=sum(r['pairs'] for r in rows),
                finite_pairs_beyond_512=sum(r['beyond_512'] for r in rows))


if __name__ == '__main__':
    print(json.dumps(audit(), indent=2))
