"""Replay both exact 2-adic first-change laws by direct integer evolution."""
from check_forced_half import packed_tick


def first(n, b):
    residue = 3*n + (1 if b else 2)
    d = (residue & -residue).bit_length() - 1
    state = n
    for t in range(d):
        assert (state & 1) == b
        state = packed_tick(state, 1-b)
    assert (state & 1) != b
    return d


if __name__ == "__main__":
    maxima = [0, 0]
    ticks = 0
    for n in range(1 << 18):
        for b in (0, 1):
            value = first(n, b)
            maxima[b] = max(maxima[b], value)
            ticks += value
    for d in range(1, 1025):
        b = 1-d%2
        n = ((1 << d) - (1 if b else 2)) // 3
        assert first(n, b) == d
    print(dict(pairs=1 << 19, maxima=maxima, unchanged_ticks=ticks, extremizers=1024))
