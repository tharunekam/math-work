"""Verify the documented nonlinear Newton recurrence on a bounded exact sample."""
from pathlib import Path
import hashlib
import json


def subs(n):
    v = n
    while True:
        yield v
        if v == 0:
            break
        v = (v - 1) & n


def main():
    limit = 64
    # B[n] has bit j = A(j,n), with no truncation in the spatial variable.
    B = [1]
    for n in range(limit):
        val = (B[n] << 1) ^ (B[n] << 2)
        for a in subs(n):
            for b in subs(n):
                if (a | b) == n:
                    val ^= (B[a] << 1) & (B[b] << 2)
        B.append(val)
    support = {0}
    center = []
    sparse_checks = 0
    readouts = 0
    for t in range(limit + 1):
        rebuilt = 0
        for n in subs(t):
            rebuilt ^= B[n]
        direct = sum(1 << (t - p) for p in support)
        assert rebuilt == direct, t
        assert B[t].bit_length() == 2 * t + 1
        if t:
            assert (B[t] >> (2 * t - 1)) & 1
            H = 1 << (t.bit_length() - 1)
            r = t - H
            bit = 0
            for u in subs(r):
                bit ^= (B[H + u] >> t) & 1
            assert bit == (0 in support)
            readouts += 1
            if t < limit and t & (t - 1) == 0:
                assert B[t + 1] >> 3 == ((B[t] << 1) | (B[t] << 2)) >> 3
                sparse_checks += 1
        center.append(int(0 in support))
        support = {p for p in range(-t-1, t+2)
                   if (p-1 in support) ^ ((p in support) or (p+1 in support))}
    assert center[:8] == [1, 1, 0, 1, 1, 1, 0, 0]
    receipt = {
        "scope": "Finite independent direct coordinate check; not a proof of unbounded mismatch.",
        "max_age": limit, "exact_whole_rows_compared": limit + 1,
        "sparse_column_checks": sparse_checks,
        "dyadic_center_readouts_compared": readouts,
        "center_prefix_65": "".join(map(str, center)),
        "script_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "lean_verified": False, "full_target_proved": False,
    }
    dest = Path(__file__).with_name("actual-coefficient-check.json")
    dest.write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps(receipt))


if __name__ == "__main__":
    main()

