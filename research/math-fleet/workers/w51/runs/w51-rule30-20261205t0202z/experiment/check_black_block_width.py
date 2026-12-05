"""Verify the R2 initial support formula by exhaustive black-wall evolution."""

import json


def bit_row(seed: int) -> list[int]:
    return [(seed >> j) & 1 for j in range(seed.bit_length())]


def black_tick(cells: list[int]) -> list[int]:
    # Read the old row with a black wall and two white exterior cells.
    padded = [1, *cells, 0, 0]
    return [padded[j + 2] ^ (padded[j + 1] | padded[j]) for j in range(len(cells) + 1)]


def first_black(seed: int, horizon: int) -> int | None:
    cells = bit_row(seed)
    for t in range(horizon):
        if cells and cells[0]:
            return t
        cells = black_tick(cells)
    return None


def required_width(run_length: int) -> int:
    return run_length if run_length % 2 else run_length - 2


def main() -> None:
    max_width = 16
    max_run = max_width + 4
    first_times = [first_black(seed, max_run) for seed in range(1 << max_width)]
    comparisons = 0
    for width in range(max_width + 1):
        counts = [0] * max_run
        for t in first_times[:1 << width]:
            if t is not None:
                counts[t] += 1
        for run in range(1, max_run + 1):
            expected = 0 if width < required_width(run) else 1 << max(0, width - run)
            assert counts[run - 1] == expected, (width, run, counts[run - 1], expected)
            comparisons += 1
    print(json.dumps({"max_support_width": max_width, "max_run_length": max_run,
                      "initial_rows": 1 << max_width, "exact_count_checks": comparisons,
                      "all_matched": True}, sort_keys=True))


if __name__ == "__main__":
    main()
