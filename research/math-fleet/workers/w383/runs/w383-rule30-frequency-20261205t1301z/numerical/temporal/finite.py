"""Check finite forward-window energies for the actual single-cell Rule 30 orbit."""
import argparse
import hashlib
import json
from pathlib import Path

def orbit(count):
    signs = bytearray(count)
    packed = bytearray((count + 7) // 8)
    row = 1
    center = 1
    reference = {0}
    for t in range(count):
        black = bool(row & center)
        signs[t] = black
        if black:
            packed[t // 8] |= 1 << (t % 8)
        if t < 128:
            assert black == (0 in reference)
            reference = {
                i for i in range(-t - 1, t + 2)
                if ((i - 1 in reference) != ((i in reference) or (i + 1 in reference)))
            }
        row = (row << 2) ^ ((row << 1) | row)
        center <<= 1
    return signs, bytes(packed)

def statistics(bits, horizon, k, correlations):
    width = 8 * k * k
    first = 4 * k * width
    block = 2 * sum(bits[:width]) - width
    window_sum = 0
    energy = 0
    discrepancy = 0
    worst = None
    witness = None
    failures = 0
    for t in range(horizon):
        n = t + 1
        window_sum += block
        energy += block * block
        discrepancy += 2 * bits[t] - 1
        if n >= first:
            slack = width * width * n - 4 * k * k * energy
            if worst is None or slack < worst:
                witness, worst = n, slack
            failures += int(slack < 0)
        block += 2 * (bits[t + width] - bits[t])
    assert window_sum * window_sum <= horizon * energy
    assert abs(window_sum - width * discrepancy) <= 2 * width * width
    selected = correlations[:width-1]
    largest = max(selected)
    return {
        "k": k,
        "width": width,
        "interval_first": first,
        "interval_last": horizon,
        "prefixes": max(0, horizon-first+1),
        "failed_energy_checks": failures,
        "minimum_energy_slack": worst,
        "first_witness_minimum": witness,
        "window_energy_at_horizon": energy,
        "window_sum_at_horizon": window_sum,
        "maximum_measured_lag_correlation": largest,
        "largest_lag_index": selected.index(largest)+1,
        "tested_lags": len(selected),
        "uniform_lag_test_at_horizon": (16*k*k*largest <= horizon) if len(selected) == width-1 else None,
    }

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("expected", type=Path)
    args = parser.parse_args()
    expected = json.loads(args.expected.read_text())
    n = expected["maximum_time_horizon"]
    bits, packed = orbit(expected["bits_used"])
    assert hashlib.sha256(packed).hexdigest() == expected["packed_le_sha256"]
    allbits = int.from_bytes(packed,"little")
    prefix = (1 << n) - 1
    correlations = [
        n - 2 * (((allbits ^ (allbits >> d)) & prefix).bit_count())
        for d in range(1,512)
    ]
    assert sum(bits[:n]) == expected["black_center_at_horizon"]
    for row in expected["records"]:
        actual = statistics(bits,n,row["k"],correlations)
        assert actual == row, (actual,row)
        print(f"k={row['k']} width={row['width']} checked={row['prefixes']} failed={row['failed_energy_checks']}")
    print(f"verified {len(bits)} center bits, sha256={hashlib.sha256(packed).hexdigest()}")

if __name__ == "__main__":
    main()
