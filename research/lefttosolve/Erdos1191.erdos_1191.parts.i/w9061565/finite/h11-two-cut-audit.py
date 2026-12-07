"""Independent interval-mask audit for the two-cut collision certificates."""

import csv
from collections import defaultdict
from hashlib import sha256
import json
from pathlib import Path


def crossing_mask(left, right):
    # Bits for cut indices in (left, right].
    return ((1 << (right - left)) - 1) << (left + 1)


def require(ok, description):
    if not ok:
        raise ValueError(description)


def audit(folder):
    data = (folder / "h11.txt").read_bytes()
    require(sha256(data).hexdigest() == "5f9dc1165c267d37af171e953e72d6cfe121e5b4c31bbfbc9966f96600a850cd", "input hash")
    x = list(map(int, data.splitlines()))
    n = len(x)
    gt = [0] + [y - z - 1 for z, y in zip(x, x[1:])]
    movable_mask = sum(1 << q for q in range(1, n) if gt[q] > 0)
    live = {(t, s): movable_mask & (-1 << (t + 1))
            for t in range(1, 9) for s in range(1, gt[t] + 1)}

    def difference(i, j, cuts):
        return x[j] - x[i] - sum(h for q, h in cuts if i < q <= j)

    def check_pair_witness(i, j, u, v, cuts):
        require(0 <= i < j < n and 0 <= u < v < n and (i,j) != (u,v), "index witness")
        require(difference(i,j,cuts) == difference(u,v,cuts), "difference collision")

    with (folder / "h11-two-cut-cover.csv").open() as f:
        for row in csv.DictReader(f):
            t,s,i,j,u,v = map(int, row.values())
            check_pair_witness(i,j,u,v,[(t,s)])
            # A cut can repair a known collision only on exactly one crossing interval.
            live[t,s] &= crossing_mask(i,j) ^ crossing_mask(u,v)

    expected = {}
    for (t,s), mask in live.items():
        while mask:
            bit = mask & -mask
            q = bit.bit_length() - 1
            expected[t,s,q] = gt[q]
            mask ^= bit

    residual = defaultdict(set)
    with (folder / "h11-two-cut-residual.csv").open() as f:
        for row in csv.DictReader(f):
            t,s,q,h,i,j,u,v = map(int, row.values())
            require((t,s,q) in expected and 1 <= h <= expected[t,s,q], "extraneous residual")
            require(h not in residual[t,s,q], "duplicate residual")
            check_pair_witness(i,j,u,v,[(t,s),(q,h)])
            residual[t,s,q].add(h)
    require(set(expected) == set(residual), "missing residual cut")
    for key, cap in expected.items():
        require(len(residual[key]) == cap, "incomplete residual amounts")
    # Sum of the allowed amounts over all q>t telescopes to span less #gaps.
    count = sum(gt[t] * (x[-1] - x[t] - (n - 1 - t)) for t in range(1, 9))
    explicit = sum(expected.values())
    return {"ordered_choices": count, "residual_cut_triples": len(expected),
            "checked_residual_amounts": explicit, "uniformly_blocked": count - explicit}


if __name__ == "__main__":
    print(json.dumps(audit(Path(__file__).resolve().parent), indent=2))
