"""Generate the mixed-clock induction masks and cross-check all transitions."""

from pathlib import Path

WORDS = ("10011" + "0" * 9, "11011" + "0" * 9)
ALL = frozenset(range(64))


def tick(state, wall, external):
    bits = [(state >> j) & 1 for j in range(6)]
    inputs = [wall, *bits, external]
    return sum((inputs[i] ^ (inputs[i + 1] | inputs[i + 2])) << i for i in range(6))


def image(states, wall):
    return frozenset(tick(s, wall, z) for s in states for z in (0, 1))


def fill(states, word):
    result = [states]
    for w in word:
        result.append(image(result[-1], int(w)))
    return result


def zero_closure(states):
    while (new := states | image(states, 0)) != states:
        states = new
    return states


def mask(states):
    return sum(1 << s for s in states)


def tables():
    levels = [ALL]
    paths = []
    for _ in range(3):
        rows = [fill(levels[-1], w) for w in WORDS]
        levels.append(zero_closure(rows[0][-1] | rows[1][-1]))
        paths.append(rows)
    assert [len(s) for s in levels] == [64, 16, 11, 11]
    assert levels[-1] == levels[-2]
    assert all(image(s, 0) <= s for s in levels)
    assert all(s & 1 for s in levels[-1])
    for phase_row, word in zip(paths[-1], WORDS):
        assert all(len({int(c) | (s & 1) for s in states}) == 1
                   for c, states in zip(word, phase_row))
    return paths


def lean_tables(paths):
    phases = []
    stable = []
    for li, rows in enumerate(paths):
        level = ["fresh", "once", "stable"][li]
        for m, states in enumerate(rows):
            label = ("false", "true")[m]
            masks = ", ".join(f"0x{mask(s):x}" for s in states)
            phases.append(f"  | .{level}, {label} => [{masks}]")
            if li == 2:
                phase_values = [int(c) | (next(iter(s)) & 1) for c, s in zip(WORDS[m], states)]
                bits = sum(v << j for j, v in enumerate(phase_values))
                stable.append(f"  | {label} => 0x{bits:x}")
    return ("private def masks : Stage → Bool → List Nat\n" + "\n".join(phases) +
            "\n\nprivate def visible : Bool → Nat\n" + "\n".join(stable) + "\n")


if __name__ == "__main__":
    print(lean_tables(tables()), end="")
