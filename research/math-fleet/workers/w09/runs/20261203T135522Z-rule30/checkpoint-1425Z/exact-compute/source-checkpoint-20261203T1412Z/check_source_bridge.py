"""Check the dyadic source bridge directly from the spacetime field of 11 pairs."""

import json


def step30(row):
    return (row << 1) ^ (row | (row >> 1))


def step150(row):
    return (row << 1) ^ row ^ (row >> 1)


def bit(row, index):
    return (row >> index) & 1


def source_checks():
    # Largest end age checked is 4^2*32+31 = 543.
    origin = 543
    row = 1 << origin
    centers = []
    pairs = []
    for age in range(origin + 1):
        centers.append(bit(row, origin))
        pairs.append(row & (row >> 1))
        row = step30(row)
    kernel = [1 << origin]
    for horizon in range(480):
        kernel.append(step150(kernel[-1]))
    summaries = []
    for k in range(6):
        h = 1 << k
        for a in (1, 2):
            length = ((4 ** a) - 1) * h
            odd = []
            edge_phase_counts = {}
            for r in range(h):
                start = h + r
                end = start + length
                contributions = pairs[start:end]
                # Forward inhomogeneous Rule 150 evolution from zero, driven by the
                # actual horizontal 11 field at times start through end-1.
                field = 0
                for defect in contributions:
                    field = step150(field) ^ defect
                source = bit(field, origin)
                # Independent convolution using masks from an origin impulse.
                weighted_rows = [
                    defect & kernel[length - 1 - i] for i, defect in enumerate(contributions)
                ]
                direct = sum(x.bit_count() for x in weighted_rows) % 2
                actual = centers[end] ^ centers[start]
                assert source == direct == actual, (k, a, r)
                if source:
                    odd.append(r)
                # Check the sum of EACH individual moving edge's contributions.
                # Left product is x(t,-t+j)*x(t,-t+j+1), and right is x(t,t-j)*x(t,t-j+1).
                for d in range(k):
                    q = 1 << (d + 1)
                    if not d <= r <= h - 2*q + 1:
                        continue
                    counts = edge_phase_counts.setdefault(d, {"offsets": 0, "diagonal_parities": 0,
                                                             "nonzero_weighted_source_events": 0})
                    counts["offsets"] += 1
                    for j in range(d+1):
                        for side in (-1, 1):
                            count = sum(
                                bit(v, origin + side * (start + i - j))
                                for i, v in enumerate(weighted_rows)
                            )
                            assert count % 2 == 0, (k, a, r, d, j, side)
                            counts["diagonal_parities"] += 1
                            counts["nonzero_weighted_source_events"] += count
            summaries.append({"k": k, "H": h, "a": a, "L": length, "odd_offsets": odd,
                              "edge_checks_by_cutoff_d": edge_phase_counts})
    return summaries


def center_comparisons():
    # Same upper age as check_dyadic.py. Select only complete H-wide blocks.
    stop = 65540
    centers = bytearray()
    row = 1
    for age in range(stop + 1):
        centers.append(bit(row, age))
        row = (row << 2) ^ ((row << 1) | row)
    report = []
    for k in range(16):
        h = 1 << k
        for a in range(1, 9):
            dest = (4**a)*h
            if dest+h-1 > stop:
                break
            mismatches = [r for r in range(h) if centers[h+r] != centers[dest+r]]
            lo = max(0, k-3)
            hi = min(h-1, h//2+1)
            first_interior_range = next((r for r in mismatches if lo <= r <= hi), None)
            report.append({"k": k, "H": h, "a": a, "end_age": dest+h-1,
                           "first_mismatch": next(iter(mismatches), None),
                           "mismatch_count": len(mismatches),
                           "first_mismatch_in_growing_strip_interval":
                               first_interior_range if k >= 3 else None})
    return report


if __name__ == "__main__":
    checks = source_checks()
    comparisons = center_comparisons()
    for entry in checks:
        block = next(c for c in comparisons if (c["k"], c["a"]) == (entry["k"], entry["a"]))
        assert len(entry["odd_offsets"]) == block["mismatch_count"]
        assert next(iter(entry["odd_offsets"]), None) == block["first_mismatch"]
    print(json.dumps({"source_and_edge_tests": checks, "observed_blocks": comparisons}, indent=2))
