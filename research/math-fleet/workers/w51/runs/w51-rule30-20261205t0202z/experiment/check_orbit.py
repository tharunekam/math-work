"""Check the row identities on finite Boolean inputs, independently of Lean."""

import json


def extend(row):
    edge = row.bit_length() - 1
    below = (row >> (edge - 1)) & 1 if edge else 0
    return (row & ~(1 << edge)) | ((1 - below) << edge) | (1 << (edge + 1))


def full_step(row):
    return (row << 1) ^ (row | (row >> 1))


def stripe_depth(row):
    edge = row.bit_length() - 1

    def bit(index):
        return (row >> index) & 1 if index >= 0 else 0

    depth = 0
    while bit(edge - 1 - depth) != bit(edge - 2 - depth):
        depth += 1
    return depth


def step_code(word, width):
    return (word ^ ((word << 1) | (word << 2))) & ((1 << width) - 1)


def rewind_code(word, width):
    predecessor = 0
    for index in range(width):
        parents = ((predecessor << 1) | (predecessor << 2)) >> index
        predecessor |= (((word >> index) ^ parents) & 1) << index
    return predecessor


def iterate_code(op, row, width, ticks):
    for _ in range(ticks):
        row = op(row, width)
    return row


def check():
    row_cases = 0
    for row in range(1, 1024):
        padded = row << 2
        assert full_step(extend(padded)) == extend(full_step(padded))
        assert stripe_depth(padded) == stripe_depth(full_step(padded))
        assert stripe_depth(extend(padded)) == stripe_depth(padded) + 1
        row_cases += 1

    code_cases = 0
    for width in range(1, 10):
        d = width - 1
        for word in range(1 << width):
            assert rewind_code(step_code(word, width), width) == word
            assert step_code(rewind_code(word, width), width) == word
            assert iterate_code(step_code, word, width, 2**d - d) == iterate_code(
                rewind_code, word, width, d
            )
            code_cases += 1

    clock_cases = 0
    observed_ticks = 0
    for row in range(2, 128):
        initial_edge = row.bit_length() - 1
        for clock in range(32):
            x = row
            y = extend(extend(extend(row)))
            for tick in range(6):
                interior = (1 << (initial_edge + tick)) - 1
                assert ((x ^ y) & interior) == 0
                assert ((x | (x >> 1)) & 1) == ((y | (y >> 1)) & 1)
                wall = (clock >> tick) & 1
                x = (full_step(x) & ~1) | wall
                y = (full_step(y) & ~1) | wall
                observed_ticks += 1
            clock_cases += 1
    return dict(
        nonempty_rows=row_cases,
        arbitrary_prefixes=code_cases,
        arbitrary_forced_eastern_runs=clock_cases,
        verified_forced_row_pairs=observed_ticks,
    )


if __name__ == "__main__":
    print(json.dumps(check(), indent=2))
