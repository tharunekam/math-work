"""Independent exact checks for general integer jumps mH in the Rule 150 kernel."""

import json


def valuation(n):
    return (n & -n).bit_length() - 1


def kernel(n):
    value = 1
    for _ in range(n):
        value = (value << 2) ^ (value << 1) ^ value
    return value


def kernel_digits():
    for m in range(256):
        value = kernel(m)
        below_center = value & ((1 << m) - 1)
        assert below_center.bit_count() % 2 == m.bit_count() % 2
        assert (value >> m) & 1
        assert (value >> (m+1)) & 1 == valuation(m+1) % 2
    for q in range(1, 2048, 2):
        m = 4 * q * ((1 << q.bit_length()) + 1)
        assert m % q == 0 and m % 4 == 0 and m.bit_count() % 2 == 0
    for b in (1, 3, 5, 7, 9):
        q = (1 << b)-1
        for j in range(1, q+2):
            assert (j*q).bit_count() == b
        assert ((q+2)*q).bit_count() == 2*b


def bit(row, index):
    return (row >> index) & 1


def checks():
    # All m from 2 to 24 are swept, including both vanishing/nonvanishing prefix
    # parities. At k=4, the largest age reached is 25*16+15 = 415.
    origin = 415
    rows = [1 << origin]
    masks = [1 << origin]
    for t in range(origin):
        row = rows[-1]
        rows.append((row << 1) ^ (row | (row >> 1)))
        mask = masks[-1]
        masks.append((mask << 1) ^ mask ^ (mask >> 1))
    defects = [row & (row >> 1) for row in rows]
    output = {"general_homogeneous_checks": 0, "restricted_interval_baseline_scaling_checks": 0,
              "full_block_individual_edge_checks": 0, "full_block_weighted_events": 0,
              "full_block_ODD_source_offsets": {}}
    for k in range(1, 5):
        h = 1 << k
        for r in range(h):
            s = h + r
            baseline = {}
            for m in range(2, 25):
                length = m*h
                end = s+length
                weighted = [defects[s+i] & masks[length-1-i] for i in range(length)]
                source = sum(v.bit_count() for v in weighted) % 2
                boundary = bit(rows[s], origin-h) ^ bit(rows[s], origin+h)
                mismatch = bit(rows[end] ^ rows[s], origin)
                side = valuation(m+1) % 2
                assert mismatch == (source ^ (side & boundary)), (k, r, m)
                output["general_homogeneous_checks"] += 1
                full_block = m % 4 == 0 and m.bit_count() % 2 == 0
                if full_block and source:
                    output["full_block_ODD_source_offsets"].setdefault(f"k={k},m={m}", []).append(r)
                w = (m.bit_count() + side) % 2
                for j in range(k):
                    q = 1 << (j+1)
                    restricted = j <= r <= h-2*q+1
                    if not (restricted or full_block):
                        continue
                    for sign in (-1, 1):
                        count = sum(
                            bit(v, origin + sign*(s+i-j)) for i, v in enumerate(weighted)
                        )
                        if restricted:
                            if m == 2:
                                baseline[j, sign] = count % 2
                            assert count % 2 == w*baseline[j, sign]
                            output["restricted_interval_baseline_scaling_checks"] += 1
                        if full_block:
                            assert count % 2 == 0, (k, r, m, j, sign)
                            output["full_block_individual_edge_checks"] += 1
                            output["full_block_weighted_events"] += count
    return output


if __name__ == "__main__":
    kernel_digits()
    print(json.dumps(checks(), indent=2))
