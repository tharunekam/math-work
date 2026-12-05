"""Check a projective cap completion bound against the native model's independently constructed extension domain."""
import argparse
import json
from pathlib import Path


def add(a, b):
    out, power = 0, 1
    while a or b:
        out += (a % 3 + b % 3) % 3 * power
        a //= 3
        b //= 3
        power *= 3
    return out


def project(x):
    return min(x, add(x, x))


def check(domain, proof):
    nonzero = sorted(set(proof['fixed_shorts']))
    assert nonzero == sorted(domain['fixed_shorts'])
    new = sorted(domain['possible_new_shorts'])
    assert len(set(new)) == len(new) and 0 not in new
    assert new == sorted(proof['possible_new_shorts'])
    S = set(nonzero)
    assert not S.intersection(new)
    for i, a in enumerate(nonzero):
        assert 0 < a == project(a)
        for b in nonzero[:i]:
            assert project(add(a, b)) not in S and project(add(a, add(b, b))) not in S
    blocks = proof['pairwise_incompatible_classes']
    assert sorted(p for row in blocks for p in row) == new
    count = 0
    for row in blocks:
        assert row
        for i, a in enumerate(row):
            assert 0 < a == project(a)
            for b in row[:i]:
                assert project(add(a, b)) in S or project(add(a, add(b, b))) in S
                count += 1
    assert proof['cap_size_upper_bound'] == len(S) + len(blocks)
    return {'fixed_shorts':len(S),'possible_new_shorts':len(new),'partition_classes':len(blocks),'checked_pairwise_incompatibilities':count,'cap_size_upper_bound':len(S)+len(blocks)}


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('original', type=Path)
    ap.add_argument('proof', type=Path)
    args = ap.parse_args()
    initial = json.loads(args.original.read_text())
    if 'fixed_shorts' not in initial:
        initial = initial['best']
    proof = json.loads(args.proof.read_text())
    print(json.dumps(check(initial,proof),sort_keys=True))
