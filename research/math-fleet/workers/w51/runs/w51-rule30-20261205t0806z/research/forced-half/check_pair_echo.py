"""Replay pair readout, finite western edges and the exact parity echo bound."""
import json


def tick(x, driver=0):
    return (x >> 1) ^ (x | (2 * x + driver))


def prefix(x, driver, length):
    trace = 0
    for t in range(length):
        trace |= (x & 1) << t
        x = tick(x, (driver >> t) & 1)
    return trace


def check():
    windows = independent_exteriors = masked_windows = 0
    for depth in range(8):
        size = 1 << (depth + 1)
        signatures = {}
        for driver in range(1 << depth):
            inverse = {}
            for n in range(size):
                output = prefix(n, driver, depth + 1)
                assert output not in inverse
                inverse[output] = n
                key = (output, driver & ~output)
                assert signatures.setdefault(key, n) == n
                windows += 1
                for exterior in range(1, 4):
                    assert prefix(n + size * exterior, driver, depth + 1) == output
                    independent_exteriors += 1
            assert len(inverse) == size
        assert len(signatures) == 2 * 3**depth
        masked_windows += len(signatures)

    comparisons = sharp = largest = 0
    for n in range(1, 1024):
        height = n.bit_length() - 1
        states = [n]
        for t in range(60):
            before = states[-1]
            after = tick(before)
            assert after.bit_length() == before.bit_length() + 1
            states.append(after)
        for t in range(12):
            for u in range(t + 1, 25):
                difference = states[t] ^ states[u]
                depth = (difference & -difference).bit_length() - 1
                assert all((states[t+i] ^ states[u+i]) % 2 == 0 for i in range(depth))
                assert (states[t+depth] ^ states[u+depth]) % 2 == 1
                assert depth <= height + u
                largest = max(largest, depth)
                sharp += depth == height + u
                comparisons += 1

    rows = [1]
    for _ in range(90):
        x = rows[-1]
        rows.append((x << 2) ^ ((x << 1) | x))
    def physical(t, x):
        return 0 if t+x < 0 else (rows[t] >> (t+x)) & 1
    physical_windows = 0
    for c in range(-40, 31):
        for t in range(12):
            for u in range(t+1, 25):
                D = abs(c+u)
                assert any(physical(t+i, c) == 0 and physical(t+i, c+1) != physical(u+i, c+1)
                           for i in range(D)) or any(
                    physical(t+i, c) != physical(u+i, c) for i in range(D+1))
                physical_windows += 1

    n = 1
    for k in range(128):
        assert 3*n+1 == 1 << (2*k+2) and n.bit_length()-1 == 2*k
        assert prefix(n, 0, 2*k+3) == (1 << (2*k+2)) - 1
        n = 4*n+1
    return {"readout_windows": windows, "masked_signatures": masked_windows, "independent_exteriors": independent_exteriors,
            "positive_integer_seeds": 1023, "parity_shift_pairs": comparisons,
            "largest_observed_disagreement_age": largest, "saturated_comparisons": sharp,
            "singleton_pair_windows": physical_windows, "alternating_extremal_seeds": 128, "release": "4.33.1", "root_proved": False}


if __name__ == "__main__":
    print(json.dumps(check(), indent=2, sort_keys=True))
