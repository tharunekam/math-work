"""Independently check the finite gate observations and the two ether trap entries."""
import json
import re
import sys
from pathlib import Path


def cells(code, width):
    return tuple(bool((code >> i) & 1) for i in range(width))


def tick(state, boundary):
    return tuple(left ^ (middle or right) for left, middle, right in
                 zip((boundary,) + state, state, state[1:] + (False,)))


def first_gates(code, number):
    initial = cells(code, 2 * number)
    state = initial + (False,) * (2 * number)
    samples = []
    for t in range(2 * number):
        if t % 2:
            samples.append(state[0])
        state = tick(state, t % 2 == 0)
    return tuple(samples)


def sponsor_tables(source):
    # Only consume the two literal lists in the pinned sponsor module.
    def decode(row):
        return tuple(token == "true" for token in row.split(", "))
    ether_text = source.split("def etherTable :", 1)[1].split("\n\n", 1)[0]
    ether = [decode(row) for row in re.findall(r"\[([a-z, ]+)\]", ether_text)]
    assert len(ether) == 7 and all(len(row) == 4 for row in ether)
    wall_text = source.split("def wallStates :", 1)[1].split("\n\n", 1)[0]
    walls = {(int(phase), decode(row)) for phase, row in
             re.findall(r"\((\d), \[([a-z, ]+)\]\)", wall_text)}
    assert all(len(row) == 13 for _, row in walls)
    return ether, walls


def entry(ether, walls, code, initial_phase=1):
    state = cells(code, 40)
    for t in range(15):
        phase = (t + initial_phase) % 4
        west = tuple(ether[(4 + j) % 7][phase] for j in range(6))
        if state[:6] == west and (phase, state[6:19]) in walls:
            return {"tick": t, "phase": phase, "initial_right_mask": code}
        state = tick(state, t % 2 == 0)
    raise ValueError(f"missing ether entry for {code}")


def main(path):
    ether, walls = sponsor_tables(path.read_text())
    word = (True, False, True, False, True)
    passing = [z for z in range(1024) if first_gates(z, 5) == word]
    minimum = min(z.bit_count() for z in passing)
    best = [z for z in passing if z.bit_count() == minimum]
    assert (minimum, best) == (3, [112, 176])
    entries = [entry(ether, walls, z) for z in best]
    assert [r["tick"] for r in entries] == [7, 6]
    sample_totals = [sum(first_gates(z, h) == word[:h] and z.bit_count() <= 2
                         for z in range(2 ** (2 * h))) for h in range(1, 6)]
    assert sample_totals == [1, 4, 3, 7, 0]
    west = [int(ether[(3 - j) % 7][1]) for j in range(1, 8)]
    assert west == [1, 1, 0, 0, 0, 0, 1]
    other_word = (False, True, False, True)
    match = [z for z in range(256) if first_gates(z, 4) == other_word]
    other_min = min(z.bit_count() for z in match)
    other_best = [z for z in match if z.bit_count() == other_min]
    assert (other_min, other_best) == (5, [31, 47])
    other_entries = [entry(ether, walls, z, 3) for z in other_best]
    two_ticks = []
    for z in other_best:
        state = tick(tick(cells(z, 16), True), False)
        two_ticks.append(sum(1<<i for i, b in enumerate(state) if b))
    assert two_ticks == best
    return dict(opposite_phase={"prefix_width": 8, "examined_masks": 256,
                                "matching_prefixes": len(match), "smallest_population": other_min,
                                "minimum_masks": other_best, "two_tick_images": two_ticks,
                                "wall_entries": other_entries},
                phase_one_west=west, prefix_width=10, examined_masks=1024,
                matching_prefixes=len(passing), smallest_population=minimum,
                minimum_masks=best, support_at_most_two_through_one_to_five=sample_totals,
                wall_entries=entries)


if __name__ == "__main__":
    print(json.dumps(main(Path(sys.argv[1])), indent=2))
