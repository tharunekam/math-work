"""Check a specific spatial-reflection pairing proposal on actual singleton rows."""
import hashlib
import json
from pathlib import Path


def main():
    k, m, r = 2, 12, 0
    H = 2 ** k
    start = H + r
    stop = (m + 1) * H + r
    origin = stop + 1
    rows = [1 << origin]
    kernels = [1 << origin]
    for _ in range(stop):
        x, mask = rows[-1], kernels[-1]
        rows.append((x << 1) ^ (x | (x >> 1)))
        kernels.append((mask << 1) ^ mask ^ (mask >> 1))

    # Independent set-based realization of the identical Boolean local rule.
    support = {0}
    for t, row in enumerate(rows):
        exact = {p for p in range(-t, t + 1) if (row >> (p + origin)) & 1}
        assert exact == support
        support = {p for p in range(-t-1, t+2)
                   if (p-1 in support) ^ ((p in support) or (p+1 in support))}

    all_counts = {"west": 0, "axis": 0, "east": 0}
    interior_counts = all_counts.copy()
    edge_counts = {}
    center = lambda t: (rows[t] >> origin) & 1
    forced = 0
    for t in range(start, stop):
        b = rows[t] & (rows[t] >> 1)
        forced = (forced << 1) ^ forced ^ (forced >> 1) ^ b
        weighted = b & kernels[stop - 1 - t]
        for p in range(-t, t):
            if not (weighted >> (p + origin)) & 1:
                continue
            side = "west" if p < 0 else "east" if p > 0 else "axis"
            all_counts[side] += 1
            if min(t+p, t-p) >= k:
                interior_counts[side] += 1
            else:
                key = f"{side}:{min(t+p,t-p)}"
                edge_counts[key] = edge_counts.get(key, 0) + 1
    assert all(n % 2 == 0 for n in edge_counts.values())
    actual = center(start) ^ center(stop)
    assert actual == (forced >> origin) & 1 == sum(all_counts.values()) % 2
    assert actual == sum(interior_counts.values()) % 2 == 1
    assert interior_counts["axis"] % 2 == 0
    assert (interior_counts["west"] + interior_counts["east"]) % 2 == 1
    receipt = {
        "tested_proposal": "Kernel reflection pairs every off-axis actual horizontal11 source, leaving axis parity.",
        "verdict": "REFUTED on the indicated exact actual singleton slab.",
        "k": k, "H": H, "m": m, "r": r, "start": start, "stop": stop,
        "center_start": center(start), "center_stop": center(stop),
        "all_weighted_horizontal11_events": all_counts,
        "interior_events_after_shallow_edges_removed": interior_counts,
        "shallow_edge_events_by_side_depth": edge_counts,
        "source_xor": actual,
        "script_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "lean_verified": False, "full_target_proved": False,
    }
    dest = Path(__file__).with_name("reflection-pairing-counterexample.json")
    dest.write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps(receipt))


if __name__ == "__main__":
    main()

