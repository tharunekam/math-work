"""Independently compare the first spatial and temporal period defects of western halves."""
import json
from collections import Counter
from check_forced_half import packed_tick


def replay():
    supports = 9
    phases = [0, 1, 7, 18]
    pairs, histogram, witnesses = 0, Counter(), {}
    for p in range(1, 7):
        for word in range(1, 1 << p):
            w = [(word >> i) & 1 for i in range(p)]
            for init in range(1 << supports):
                rows = [init]
                for t in range(2 * max(phases) + supports + 2 * p):
                    rows.append(packed_tick(rows[-1], w[t % p]))
                for T in phases:
                    diff = rows[T] ^ rows[T + p]
                    assert diff
                    predicted = (diff & -diff).bit_length() - 1
                    observed = next(d for d in range(supports + T + p)
                                    if ((rows[T + d] ^ rows[T + d + p]) & 1))
                    assert observed == predicted
                    phase = w[(T + observed) % p]
                    if phase:
                        wanted = w[(T + observed + 1) % p]
                        assert any((rows[u] & 1) == wanted for u in [T + observed, T + observed + p])
                    kind = "black" if phase else "white"
                    histogram[kind] += 1
                    previous = witnesses.get(kind)
                    if previous is None or observed > previous["delay"]:
                        witnesses[kind] = dict(delay=observed, T=T, period=p, word=word, initial=init)
                    pairs += 1
    return dict(support_below=supports, periods=list(range(1, 7)), starting_times=phases,
                compared_pairs=pairs, phase_counts=dict(histogram), longest=witnesses)


if __name__ == "__main__":
    print(json.dumps(replay(), indent=2))
