"""Enumerate only the free white phases, then replay each finite western row."""
import json
from check_forced_half import packed_tick, coordinate_tick


def check(K, p, word):
    def phase(t):
        return (word >> (t % p)) & 1
    white = [t for t in range(K) if not phase(t)]
    driver = sum(phase(t) << t for t in range(K))
    law = sum((phase(t) and not phase(t + 1)) << t for t in range(K))
    rows, hist = set(), {}
    best, witness = -1, None
    for i in range(1 << len(white)):
        trace = law | sum(((i >> j) & 1) << t for j, t in enumerate(white))
        a, b, init = driver, trace, 0
        for j in range(K):
            init |= (b & 1) << j
            a, b = b, (b >> 1) ^ (b | a)
        assert init not in rows
        rows.add(init)
        state = init
        for hit in range(4*K + 100):
            bit = state & 1
            if hit < K:
                assert bit == (trace >> hit) & 1
            if phase(hit) and bit == phase(hit + 1):
                break
            state = packed_tick(state, phase(hit))
        else:
            raise AssertionError((K, p, word, init))
        assert hit >= K
        hist[hit] = hist.get(hit, 0) + 1
        if hit > best:
            best = hit
            witness = dict(assignment=i, initial=str(init), trace=str(trace))
    row = [(int(witness["initial"]) >> j) & 1 for j in range(K)]
    for t in range(best + 1):
        assert bool(phase(t) and row[0] == phase(t + 1)) == (t == best)
        row = coordinate_tick(row, phase(t))
    return dict(width=K, period=p, word=word, white_positions=len(white), survivors=len(rows),
                maximum=best, witness=witness, histogram=hist)


if __name__ == "__main__":
    print(json.dumps([check(64, 8, w) for w in [255] + [255 ^ (1 << j) for j in range(8)]], indent=2))
