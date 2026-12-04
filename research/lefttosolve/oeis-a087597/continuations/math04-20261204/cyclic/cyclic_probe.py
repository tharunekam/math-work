"""Check two new finite leading-slope denominator families in A087597."""

from hashlib import sha256
from math import gcd, isqrt
import json
from pathlib import Path


def inspect(denominator, expected_period):
    modulus = denominator**2
    multiplier = 5
    # One bit for each possible post-tenths remainder 5*a^2 mod c^2.
    eligible = bytearray(modulus)
    for a in range(modulus):
        if gcd(a, denominator) == 1:
            eligible[multiplier*a*a % modulus] = 1
    residue_count = sum(eligible)
    visited_eligible = 0
    cycles = 0
    survivors = []
    repunit = 10**expected_period - 1
    spectrum = {}
    chain = sha256()
    for start in range(modulus):
        if not eligible[start]:
            continue
        digits = []
        r = start
        while True:
            if eligible[r]:
                eligible[r] = 0
                visited_eligible += 1
            d, r = divmod(10*r, modulus)
            digits.append(d)
            if r == start:
                break
        assert len(digits) == expected_period
        # The entire word includes the last-to-first difference. Any cyclic
        # rotation multiplies the numerator by 10 modulo repunit, a unit.
        num = 0
        for a, b in zip(digits, digits[1:] + digits[:1]):
            num = 10*num + abs(a-b)
        reduced = repunit // gcd(repunit, num)
        if isqrt(reduced)**2 == reduced:
            survivors.append({"first_remainder": start, "cyclic_denominator": str(reduced)})
        key = str(len(str(reduced)))
        spectrum[key] = spectrum.get(key, 0) + 1
        chain.update(f"{start} {reduced}\n".encode("ascii"))
        cycles += 1
    assert visited_eligible == residue_count
    return dict(denominator=denominator, squared_modulus=modulus, word_period=expected_period,
                distinct_eligible_remainders=residue_count, relevant_rotation_orbits=cycles,
                denominator_decimal_lengths=spectrum, survivors=survivors,
                start_and_reduced_denominator_rows_sha256=chain.hexdigest())


if __name__ == "__main__":
    rows = [inspect(759, 506), inspect(1461, 486)]
    report = dict(input_denominator_range="only 759 and 1461",
                  output_test="Reduced denominator of the cyclic difference fraction is a square",
                  rows=rows, program_sha256=sha256(Path(__file__).read_bytes()).hexdigest())
    print(json.dumps(report, indent=2, sort_keys=True))
