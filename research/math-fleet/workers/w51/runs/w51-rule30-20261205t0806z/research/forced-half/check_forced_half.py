"""Replay the forced western half in bit-packed and independent coordinate form."""
from collections import Counter
import json


def packed_tick(state, driver):
    return (state >> 1) ^ (state | (state << 1) | driver)


def coordinate_tick(row, driver):
    ext = [driver] + row + [0, 0]
    return [ext[j + 2] ^ (ext[j + 1] | ext[j]) for j in range(len(row) + 1)]


def census(K, max_period):
    table = []
    cases = 0
    for p in range(1, max_period + 1):
        counts, maxima = Counter(), {}
        witness = {}
        for word in range(1, 1 << p):
            w = [(word >> i) & 1 for i in range(p)]
            cls = "H1" if any(w[i] and w[(i + 1) % p] for i in range(p)) else "H2"
            for init in range(1 << K):
                state = init
                for t in range(700):
                    a, b = w[t % p], w[(t + 1) % p]
                    if a and (state & 1) == b:
                        break
                    state = packed_tick(state, a)
                else:
                    raise AssertionError((K, p, word, init))
                cases += 1
                counts[cls] += 1
                if t > maxima.get(cls, -1):
                    maxima[cls] = t
                    witness[cls] = [word, init]
                if p == 1:
                    d = 0
                    while ((init >> d) & 1) == (d % 2):
                        d += 1
                    assert t == d
        for cls, (word, init) in witness.items():
            w = [(word >> i) & 1 for i in range(p)]
            row = [(init >> j) & 1 for j in range(K)]
            state = init
            for t in range(maxima[cls] + 1):
                assert state == sum(bit << j for j, bit in enumerate(row))
                a, b = w[t % p], w[(t + 1) % p]
                assert bool(a and row[0] == b) == (t == maxima[cls])
                state = packed_tick(state, a)
                row = coordinate_tick(row, a)
        table.append(dict(period=p, counts=dict(counts), maxima=maxima, witnesses=witness))
    return dict(support_below=K, maximum_period=max_period, nonwhite_driver_cases=cases, table=table)


if __name__ == "__main__":
    print(json.dumps(census(9, 6), indent=2))
