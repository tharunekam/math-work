"""Replay the 20-shift ordinary-kernel certificate on all 12-bit white-wall seeds."""
import json


def fold(word, stride, rounds):
    for exponent in range(rounds):
        word |= word >> ((1 << exponent)*stride)
    return word


def replay():
    groups = progressions = latest = 0
    mask = (1 << 32) - 1
    for n in range(1 << 12):
        state, whites = n, 0
        for t in range(450):
            whites |= (1 - (state & 1)) << t
            state = (state >> 1) ^ (state | (2*state))
        for p in range(2, 33):
            word = fold(whites, p, 4) | (fold(whites, p, 2) >> (16*p))
            assert word & mask == mask
            groups += 1
            for a in range(32):
                k = next(k for k in range(20) if whites >> (a+k*p) & 1)
                assert a+k*p < 450
                latest = max(latest, a+k*p)
                progressions += 1
    return dict(finite_western_bits=12, seeds=4096, strides=[2, 32], starts=[0, 31],
                covered_folded_words=groups, scalar_progressions=progressions,
                witness_k_at_most=19, witness_tick_at_most=latest, ordinary_kernel_pilots=[66, 1460],
                full_ground_kernel_receipt=False)


if __name__ == "__main__":
    print(json.dumps(replay(), indent=2))
