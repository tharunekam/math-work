"""Exact small witnesses on the single-seed Rule 30 orbit. Python standard library only."""

import argparse
import json


# Low 256 bits of Rule30Window.centerBits, at kit commit a3cb8cac34ce.
KIT_PREFIX_256 = int(
    "fa9b718d8d0769bf81f9e6260eb8e5df1016d8e3483a8f0fd5a986ae75c9a33b", 16
)
FIRST_EIGHT = [1, 1, 0, 1, 1, 1, 0, 0]
RADIUS = 4


def bit_at(age, position, row):
    # row is packed with the leftmost site -age at bit 0.
    index = age + position
    return (row >> index) & 1 if index >= 0 else 0


def bool_rows(stop):
    """Literal west-to-east list with zero exterior, independent of the integer update."""
    row = [True]
    result = []
    for age in range(stop + 1):
        result.append(row)
        padded = [False, False, *row, False, False]
        row = [
            left != (center or right)
            for left, center, right in zip(padded, padded[1:], padded[2:])
        ]
    return result


def packed_samples(exponents):
    heights = [1 << k for k in exponents]
    stop = max(heights) + 4
    want_times = set(range(5))
    for height in heights:
        want_times.update(range(height, height + 5))
    samples = {}
    prefix = 0
    row = 1
    # Rule30Window.row uses origin K at every time and stepRow from the kit.
    origin = stop
    fixed_row = 1 << origin
    literal = bool_rows(132)
    first = []
    for age in range(stop + 1):
        # Entire rows agree in both representations. row_testBit applies as age <= K.
        assert fixed_row == row << (origin - age)
        if age in want_times:
            samples[age] = row
        center = bit_at(age, 0, row)
        if age < 256:
            prefix |= center << age
        if age < 8:
            first.append(center)
        if age < len(literal):
            # Compare the full finite support, not just a reflection-invariant center trace.
            check = sum(1 << i for i, cell in enumerate(literal[age]) if cell)
            assert row == check, age
        row = (row << 2) ^ ((row << 1) | row)
        fixed_row = (fixed_row << 1) ^ (fixed_row | (fixed_row >> 1))
    assert first == FIRST_EIGHT
    prefix_length = min(256, stop + 1)
    assert prefix == KIT_PREFIX_256 % (1 << prefix_length)
    return samples


def xor_all(bits):
    value = 0
    for bit in bits:
        value ^= bit
    return value


def nonnegative_submasks(mask):
    sub = mask
    while True:
        yield sub
        if sub == 0:
            break
        sub = (sub - 1) & mask


def measurements(samples, k):
    h = 1 << k

    def cell(age, site):
        return bit_at(age, site, samples[age])

    def correction(r):
        # submaskXor at offsets r=1,4 reduces to band k (H+r) r.
        # band k d v is the XOR of R d s at all submasks s of H+v.
        # R d s = cell s (s-d) in the published diagonal convention.
        diagonal = h + r
        band = xor_all(
            cell(s, s - diagonal) for s in nonnegative_submasks(h + r)
        )
        # Independent derivation: follow the characteristic from (H,-r) to (H+r,0).
        # Each step's additive correction is the OR of the two eastern inputs.
        or_terms = [
            cell(h + i, -r + i + 1) | cell(h + i, -r + i + 2)
            for i in range(r)
        ]
        assert band == xor_all(or_terms)
        assert cell(h + r, 0) == cell(h, -r) ^ band
        return band, or_terms

    w1, w4 = cell(h, -1), cell(h, -4)
    b1, ors1 = correction(1)
    b4, ors4 = correction(4)
    current = [cell(h + 1, 0), cell(h + 4, 0)]
    assert xor_all(current) == w1 ^ w4 ^ b1 ^ b4
    return {
        "k": k, "H": h, "west": [w1, w4], "corrections": [b1, b4],
        "A": w1 ^ w4, "B": b1 ^ b4, "centers": current,
        "D": xor_all(current), "or_terms_1": ors1, "or_terms_4": ors4,
        "window_minus4_through_plus4": [cell(h, j) for j in range(-RADIUS, RADIUS + 1)],
    }


def first_collision(records, state, outcome):
    """Least later k, then least earlier k, with equal state and differing outcomes."""
    for end, rec in enumerate(records):
        for previous in records[:end]:
            if state(previous) == state(rec) and outcome(previous) != outcome(rec):
                return [previous["k"], rec["k"]]
    return None


def report(last_source_k):
    exponents = range(3, last_source_k + 2)
    samples = packed_samples(exponents)
    rows = [measurements(samples, k) for k in exponents]
    for row, next_row in zip(rows, rows[1:]):
        row["next_D"] = next_row["D"]
        row["next_centers"] = next_row["centers"]
    records = rows[:-1]

    def aggregate(r):
        return [r["A"], r["B"]]

    def split(r):
        return r["west"] + r["corrections"]

    def all_or_terms(r):
        return split(r) + r["or_terms_4"]

    signatures = {
        "A_B": aggregate,
        "A_B_parity_k": lambda r: aggregate(r) + [r["k"] % 2],
        "four_individual_bits": split,
        "four_individual_bits_parity_k": lambda r: split(r) + [r["k"] % 2],
        "four_bits_all_characteristic_or_terms": all_or_terms,
    }
    for radius in range(RADIUS + 1):
        def spatial(r, radius=radius):
            return r["window_minus4_through_plus4"][RADIUS-radius:RADIUS+radius+1]

        signatures[f"A_B_and_radius_{radius}"] = lambda r, spatial=spatial: aggregate(r) + spatial(r)
        signatures[f"four_bits_and_radius_{radius}"] = lambda r, spatial=spatial: split(r) + spatial(r)
    def next_d(r):
        return r["next_D"]

    collisions = {name: first_collision(records, fn, next_d) for name, fn in signatures.items()}
    equality = [r for r in records if r["A"] == r["B"]]
    collisions["A_B_restricted_to_A_equals_B"] = first_collision(equality, aggregate, next_d)
    transition_collisions = {}
    for name, state in signatures.items():
        # Same input, different next full state is a stronger test than observing only next D.
        later_state = {r["k"]: state(n) for r, n in zip(rows, rows[1:])}
        transition_collisions[name] = first_collision(records, state, lambda r: later_state[r["k"]])
    return {
        "last_row_index": (1 << (last_source_k + 1)) + 4,
        "first_eight_centers": FIRST_EIGHT,
        "literal_rows_checked_in_full": [0, 132],
        "source_k": [3, last_source_k],
        "ordering": "least second exponent, then least first exponent",
        "collisions": collisions, "full_state_transition_collisions": transition_collisions,
        "scales": records,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--last-source-k", type=int, default=15, choices=range(6, 16))
    args = parser.parse_args()
    print(json.dumps(report(args.last_source_k), indent=2))
