"""Count candidate comparisons for the H15 field involution and sorted exclusions."""
import argparse
from bisect import bisect_left
from itertools import combinations, combinations_with_replacement
from hashlib import sha256
import json
from pathlib import Path
from exception_types import split

def inspect(marks, p, g, u, shift):
    v, powers, _, lift, regular, exceptional = split(marks, p, g, u, shift)
    reciprocals = [0] + [pow(i, -1, p) for i in range(1, p)]
    off = repeated = candidates = integer_tests = 0
    for e in exceptional:
        c = (e + shift) * v
        C, D = (c % p, powers[c % (p - 1)])
        k = D * (D - C) % p
        if not k:
            if lift[D] == e + 1:
                raise ValueError('extra lift was retained twice')
            repeated += 1
            continue
        off += 1
        for A, la in enumerate(lift):
            if not la or A == D:
                continue
            B = (D + k * reciprocals[(A - D) % p]) % p
            if B < A:
                continue
            candidates += 1
            lb, lx = (lift[B], lift[(A + B - C) % p])
            if lb and lx:
                integer_tests += 1
                if la + lb == e + lx + 1:
                    raise ValueError((e, lx - 1, la - 1, lb - 1))
    keys = sorted((x + y for x, y in combinations_with_replacement(exceptional, 2)))
    if any((a == b for a, b in zip(keys, keys[1:]))):
        raise ValueError('repeated exceptional sum')
    runs = 0
    for e in exceptional:
        previous = -1
        for t in keys:
            j = bisect_left(regular, t - e)
            if j < len(regular) and regular[j] + e == t:
                raise ValueError((e, regular[j], t))
            if j != previous:
                runs += 1
                previous = j
    width = 2 ** 22
    bins = sorted({t // width for t in keys})
    membership = set(keys)
    comparisons = 0
    for b in bins:
        for e in exceptional:
            lo = bisect_left(regular, b * width - e)
            hi = bisect_left(regular, (b + 1) * width - e)
            for j in range(lo, hi):
                if e + regular[j] in membership:
                    raise ValueError(('band collision', e, regular[j]))
            comparisons += hi - lo
    f = {}
    for x in marks:
        d = (x + shift) * v
        if d % p == powers[d % (p - 1)]:
            f.setdefault(d % p, []).append(x)
    gaps = {}
    for i, marks_in_fiber in f.items():
        for a, b in combinations(marks_in_fiber, 2):
            if b - a in gaps:
                raise ValueError('repeated within-fiber difference')
            gaps[b - a] = i
    return {
        "on_graph_marks": sum(map(len, f.values())),
        "regular_marks": len(regular),
        "exceptional_on_graph": repeated,
        "exceptional_off_graph": off,
        "unordered_field_candidates": candidates,
        "actual_integer_comparisons": integer_tests,
        "EE_sums": len(keys),
        "EE_vs_ER_bounding_runs": runs,
        "band_width": width,
        "occupied_bands": len(bins),
        "rank_intervals": len(bins) * len(exceptional),
        "individual_band_comparisons": comparisons,
        "EE_vs_ER_elementary_tests": len(keys) * len(exceptional),
        "positive_fiber_gaps": len(gaps),
    }
if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('witness', type=Path)
    cli.add_argument('parameters', nargs=4, type=int)
    a = cli.parse_args()
    raw = a.witness.read_bytes()
    receipt = inspect(json.loads(raw)["marks"], *a.parameters)
    receipt["witness_sha256"] = sha256(raw).hexdigest()
    receipt["verifier_sha256"] = sha256(Path(__file__).read_bytes()).hexdigest()
    receipt["decoder_sha256"] = sha256(Path(__file__).with_name("exception_types.py").read_bytes()).hexdigest()
    print(json.dumps(receipt, sort_keys=True, indent=2))
