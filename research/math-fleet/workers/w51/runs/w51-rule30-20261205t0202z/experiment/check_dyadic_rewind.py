"""Cross-check the dyadic center-clock detector against independent evolutions."""

import hashlib
import json
from collections import Counter


def singleton_centers(last_age):
    # Physical cell x occupies bit x+t. The next row shifts this origin by one.
    rows = [1]
    for _ in range(last_age):
        row = rows[-1]
        rows.append((row << 2) ^ ((row << 1) | row))
    return rows, [(row >> t) & 1 for t, row in enumerate(rows)]


def drive(east, wall, steps):
    # Physical sites 0,1,... remain at the same bit positions.
    east = (east & ~1) | wall[0]
    for tick in range(1, steps + 1):
        east = (((east << 1) ^ (east | (east >> 1))) & ~1) | wall[tick % len(wall)]
    return east


def reverse_order(row, width):
    return int(format(row & ((1 << width) - 1), f"0{width}b")[::-1], 2)


def back(row, width):
    old = 0
    for j in range(width):
        forcing = ((old << 1) | (old << 2)) >> j
        old |= (((row >> j) ^ forcing) & 1) << j
    return old


def virtual_seed(start_row, wall, onset, depth):
    observed = drive(start_row, wall, depth - onset)
    vector = reverse_order(observed, depth + 1)
    for _ in range(depth):
        vector = back(vector, depth + 1)
    return vector


def main():
    rows, center = singleton_centers(256)
    literal_samples = 0
    for onset in range(5):
        east = rows[onset] >> onset
        for word_length in range(1, 5):
            for word in range(1 << word_length):
                wall = [(word >> j) & 1 for j in range(word_length)]
                for depth in range(max(onset, 1), 10):
                    virtual = virtual_seed(east, wall, onset, depth)
                    direct_row = drive(east, wall, (1 << depth) - onset)
                    detector = (direct_row >> ((1 << depth) - depth)) & 1
                    assert detector == ((virtual >> depth) & 1), (onset, word, depth)
                    literal_samples += 1

    first_witness = []
    offsets = Counter()
    for onset in range(49):
        east = rows[onset] >> onset
        for period in range(1, 49):
            wall = center[onset:onset + period]
            # Choose a common depth BEFORE looking for any individual mismatch.
            # Invert once at depth onset+period+24. Earlier probe bits are
            # its lower bits, because each triangular inverse uses a prefix.
            depth = onset + period + 24
            virtual = virtual_seed(east, wall, onset, depth)
            phantom = virtual & ~1
            assert phantom != 0, (onset, period, depth)
            first = (phantom & -phantom).bit_length() - 1
            actual = next(t for t in range(onset, depth + 1)
                          if wall[(t - onset) % period] != center[t])
            assert actual == first, (onset, period, first, actual)
            first_witness.append([onset, period, first])
            offsets[first - (onset + period)] += 1
    payload = json.dumps(first_witness, separators=(',', ':')).encode()
    print(json.dumps({
        "literal_dyadic_cross_checks": literal_samples, "literal_max_depth": 9,
        "sampled_onsets_inclusive": [0, 48], "sampled_periods_inclusive": [1, 48],
        "prespecified_extra_depth": 24, "tested_sampled_clocks": len(first_witness),
        "all_first_phantom_depths_equal_actual_first_failed_age": True,
        "max_absolute_depth_of_first_witness": max(v[2] for v in first_witness),
        "offset_frequencies": dict(sorted(offsets.items())),
        "ordered_witness_triples_sha256": hashlib.sha256(payload).hexdigest(),
    }, indent=2))


if __name__ == "__main__":
    main()
