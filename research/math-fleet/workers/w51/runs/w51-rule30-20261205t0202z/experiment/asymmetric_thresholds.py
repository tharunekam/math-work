"""Compute strip invariants for unequal padding thresholds with nine eastern cells."""

from hashlib import sha256
import json

WIDTH = 9
MOTIFS = ("10011", "11011")


def next_sets():
    edges = []
    top = 1 << WIDTH
    for w in (0, 1):
        branch = []
        for old in range(top):
            left = (old << 1) | w
            new0 = (left ^ (old | (old >> 1))) & (top - 1)
            new1 = (left ^ (old | (old >> 1) | (top >> 1))) & (top - 1)
            branch.append(frozenset((new0, new1)))
        edges.append(branch)
    return edges


def build_layers(gaps, edges):
    universe = frozenset(range(1 << WIDTH))
    def step(states, c):
        return frozenset.union(*(edges[c][s] for s in states))
    def run(states, m):
        trace = [states]
        for c in m:
            trace.append(step(trace[-1], int(c)))
        return trace
    def close_white(states):
        while (forward := states | step(states, 0)) != states:
            states = forward
        return states

    words = [m + "0" * q for m, q in zip(MOTIFS, gaps)]
    stages = [universe]
    layers = []
    while True:
        rows = [run(stages[-1], w) for w in words]
        layers.append(rows)
        target = close_white(rows[0][-1] | rows[1][-1])
        assert target <= stages[-1]
        if target == stages[-1]:
            break
        stages.append(target)
    return words, stages, layers


def certify(gaps, edges):
    words, stages, layers = build_layers(gaps, edges)
    masked = [[sorted({int(c) | (s & 1) for s in states})
               for c, states in zip(w, row)] for row, w in zip(layers[-1], words)]
    idle = sorted({s & 1 for s in stages[-1]})
    failures = [[m,j] for m, phase in enumerate(masked)
                for j, bits in enumerate(phase) if len(bits) != 1]
    # Independently check every transition by updating each cell from three bits.
    for rows in layers:
        for word, row in zip(words, rows):
            for k, c in enumerate(word):
                for old in row[k]:
                    for z in (0, 1):
                        bits = [int(c), *((old >> i) & 1 for i in range(WIDTH)), z]
                        nxt = sum((bits[i] ^ (bits[i+1] | bits[i+2])) << i
                                  for i in range(WIDTH))
                        assert nxt in row[k+1]
    encoded = [[[f'{sum(1<<s for s in states):x}' for states in row] for row in lev]
               for lev in layers]
    return {"min_white_after_A": gaps[0], "min_white_after_B": gaps[1],
            "stage_sizes": list(map(len, stages)), "stable_idle_bits": idle,
            "ambiguous_observations": failures, "passes": len(idle) == 1 and not failures,
            "phase_masks_sha256": sha256(json.dumps(encoded, separators=(',', ':')).encode()).hexdigest()}


if __name__ == "__main__":
    edges = next_sets()
    results = [certify(gaps, edges) for gaps in ((8,9),(9,8),(8,8),(7,9))]
    assert results[0]['passes'] and not any(v['passes'] for v in results[1:])
    print(json.dumps(results, indent=2))
