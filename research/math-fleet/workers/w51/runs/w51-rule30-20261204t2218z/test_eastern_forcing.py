"""Exact finite tests of the eastern strip and parity arguments in research.md."""

from collections import Counter
from functools import lru_cache
from itertools import product
import json


def verify_parity():
    histories = 0
    gates = 0
    for center in product((0, 1), repeat=6):
        for east_two in product((0, 1), repeat=6):
            for start in (0, 1):
                a = start
                prefix = 0
                last_color = None
                for c, b in zip(center, east_two):
                    next_a = c ^ (a | b)
                    gate = int((a, b) == (0, 1))
                    assert (a ^ prefix) ^ (next_a ^ prefix ^ c) == gate
                    if gate:
                        assert last_color != prefix
                        last_color = prefix
                        gates += 1
                    elif b:
                        assert next_a ^ prefix ^ c == 1 ^ prefix
                    a, prefix = next_a, prefix ^ c
                histories += 1
    return {"six_tick_histories": histories, "effective_gates": gates}


def forced_rows(center, seed, epochs):
    row = seed
    rows = [row]
    for tick in range(len(center) * epochs):
        boundary = center[tick % len(center)]
        row = ((row << 1) | boundary) ^ (row | (row >> 1))
        rows.append(row)
    return rows


def verify_strip():
    counts = Counter()
    first_witness = {}
    for p in range(1, 5):
        for center in product((0, 1), repeat=p):
            for seed in range(32):
                rows = forced_rows(center, seed, 30)
                for depth in range(1, 5):
                    mask = (1 << depth) - 1
                    starts = range(2, 3 + (1 << depth))
                    initial = {}
                    for index in starts:
                        initial.setdefault(rows[index * p] & mask, []).append(index)
                    assert any(len(indices) > 1 for indices in initial.values())
                    for bucket in initial.values():
                        for pos, i in enumerate(bucket):
                            for j in bucket[pos + 1:]:
                                counts["matched_initial_strip_pairs"] += 1
                                t, u = i * p, j * p
                                visible = next((r for r in range(10 * p)
                                    if not center[r % p] and
                                    (rows[t + r] ^ rows[u + r]) & 1), None)
                                if visible is None:
                                    continue
                                assert 0 < visible
                                divergence = next(r for r in range(visible)
                                    if (rows[t + r + 1] ^ rows[u + r + 1]) & mask)
                                v, w = rows[t + divergence], rows[u + divergence]
                                assert v & mask == w & mask
                                assert v & (1 << (depth - 1)) == 0
                                assert (v ^ w) & (1 << depth)
                                assert ((rows[t + divergence + 1] ^
                                         rows[u + divergence + 1]) & mask) == 1 << (depth - 1)
                                counts["witnessed_visible_mismatches"] += 1
                                first_witness.setdefault(depth, {
                                    "period_word": center, "eastern_seed": seed,
                                    "epoch_i": i, "epoch_j": j,
                                    "first_strip_divergence_tick": divergence + 1,
                                    "white_phase_observation_tick": visible,
                                    "previous_common_strip": v & mask,
                                })
    return {"counts": counts, "examples": first_witness}


def decoded(center, east):
    @lru_cache(None)
    def at(depth, start):
        if depth == 0:
            return center[start]
        right = east[start] if depth == 1 else at(depth - 2, start)
        return at(depth - 1, start + 1) ^ (at(depth - 1, start) | right)
    return at(len(east), 0)


def verify_decoder():
    endpoint_checks = 0
    for depth in range(1, 5):
        for center in product((0, 1), repeat=depth + 1):
            for east in product((0, 1), repeat=depth):
                expected = decoded(center, east)
                assert decoded(center[:-1] + (1 ^ center[-1],), east) != expected
                flopped = decoded(center, east[:-1] + (1 ^ east[-1],))
                assert (flopped != expected) == (center[-2] == 0)
                endpoint_checks += 1
    row = {0}
    center, east = [], []
    for t in range(97):
        center.append(int(0 in row))
        east.append(int(1 in row))
        row = {j for j in range(-t - 1, t + 2)
               if (j - 1 in row) ^ ((j in row) or (j + 1 in row))}
    pair_checks = 0
    for u in range(1, 49):
        assert decoded(center[u:2 * u + 1], east[u:2 * u]) == 1
        for t in range(u):
            assert decoded(center[t:t+u+1], east[t:t+u]) == 0
            assert center[t:t+u+1] != center[u:2*u+1] or east[t:t+u] != east[u:2*u]
            pair_checks += 1
    return {"two_extremal_inputs": endpoint_checks, "ordered_singleton_ages": pair_checks}


def finite_rejection():
    """Compare two driven windows, using the actual row only at the onset."""
    row = {0}
    onset = 7
    for t in range(onset):
        row = {j for j in range(-t - 1, t + 2)
               if (j - 1 in row) ^ ((j in row) or (j + 1 in row))}
    seed = sum(1 << (j - 1) for j in row if j > 0)
    word = (0, 1)
    i, j = 28, 35
    p = len(word)
    earlier, later = onset + p * i, onset + p * j
    rows = forced_rows(word, seed, later)
    east_i = tuple(rows[p*i+r] & 1 for r in range(later))
    east_j = tuple(rows[p*j+r] & 1 for r in range(later))
    assert east_i == east_j
    return {"onset": onset, "clock": word, "east_seed": seed,
            "epoch_indices": [i, j], "ages": [earlier, later],
            "identical_east_samples": later, "center_agreement_impossible_through": 2 * later}


if __name__ == "__main__":
    print(json.dumps({"parity": verify_parity(), "strip": verify_strip(),
                      "decoder": verify_decoder(), "finite_rejection": finite_rejection()},
                     indent=2))
