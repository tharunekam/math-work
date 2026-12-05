"""Reproduce the finite zero-run obstruction using integer and Boolean clocks."""

import json


def direct(clock, east, depth, start):
    outer, inner = east, clock
    answer = [clock[start]]
    for _ in range(depth):
        outer, inner = inner, [
            inner[t+1] ^ (inner[t] | outer[t]) for t in range(len(inner)-1)
        ]
        answer.append(inner[start])
    return answer


def packed(clock, east, depth, start):
    def pack(bits):
        return sum(val << t for t, val in enumerate(bits))

    outer, inner = pack(east), pack(clock)
    answer = [clock[start]]
    for _ in range(depth):
        outer, inner = inner, (inner >> 1) ^ (inner | outer)
        answer.append((inner >> start) & 1)
    return answer


def single_black_east(size):
    # Coordinate one occupies bit 0 and coordinate two bit 1.
    half = 2
    row = {2}
    trace = []
    for t in range(size):
        assert half == sum(1 << (i-1) for i in row)
        trace.append(half & 1)
        wall = t % 2
        row = {
            i for i in range(1, t+4)
            if (wall if i == 1 else (i-1 in row)) != ((i in row) or (i+1 in row))
        }
        half = ((half << 1) | wall) ^ (half | (half >> 1))
    return trace


def check(east, t):
    clock = [s % 2 for s in range(len(east))]
    bits = direct(clock, east, 142, t)
    assert bits == packed(clock, east, 142, t)
    assert bits[124:139] == [0] * 15
    return {
        "physical_tick": t,
        "depths": [124, 138],
        "bits_depths_123_through_139": "".join(map(str, bits[123:140])),
    }


if __name__ == "__main__":
    length = 310
    residues = {0, 3, 8, 13}
    # At odd ticks the center's one masks the eastern bit in the decoder.
    east = [int(t % 2 == 0 and (t // 2) % 18 in residues) for t in range(length)]
    physical = single_black_east(length)
    ones = [r for r in range(73, 148) if physical[2*r]]
    gaps = [b-a for a, b in zip(ones, ones[1:])]
    assert set(gaps) == {3, 5}
    print(json.dumps({
        "periodic_3_5_5_5_word": check(east, 24),
        "physical_single_black_at_east_two": check(physical, 148),
        "physical_gate_ones_half_ticks_73_to_147": ones,
        "physical_gate_gaps": gaps,
    }, sort_keys=True, indent=2))
