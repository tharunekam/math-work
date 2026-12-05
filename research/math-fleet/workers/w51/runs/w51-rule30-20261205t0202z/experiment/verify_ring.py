"""Replay the six physical rows and check the exact western gap bound."""
import json
from pathlib import Path


def main():
    packet = json.loads(Path(__file__).with_name("alternating-ring84.json").read_text())
    width = packet["spatial_period"]
    packed = int(packet["initial_ring_lsb_site0"], 16)
    initial = [(packed >> i) & 1 for i in range(width)]
    assert width == 84 and 0 <= packed < 2**width
    assert all(initial != initial[k:] + initial[:k] for k in range(1, width))
    row = initial
    observations = []
    for tick, pair in enumerate(packet["center_and_east"]):
        assert row[:2] == pair
        if tick:
            assert row != initial
        depths = [d for d in range(1, width + 1) if row[-d % width]]
        distances = [b - a for a, b in zip(depths, depths[1:] + [depths[0] + width])]
        assert max(distances) == 6
        observations.append(row[0] | row[1])
        row = [row[i-1] ^ (row[i] | row[(i+1) % width]) for i in range(width)]
    assert row == initial and packet["temporal_period"] == len(observations) == 6
    assert observations == [1, 1, 1, 0, 1, 0]
    assert packet["white_observations"] == [observations[i] for i in [1, 3, 5]]
    print("Verified spatial period 84, temporal period 6 and maximum black-site gap 6 in every row.")


if __name__ == "__main__":
    main()
