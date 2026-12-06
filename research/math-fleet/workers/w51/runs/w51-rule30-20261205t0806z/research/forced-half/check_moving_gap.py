"""Compare farthest black fronts and protected fronts with nonzero rows beyond the gap."""
from check_forced_half import packed_tick


def replay():
    finite = internal = furthest = 0
    for n in range(1, 1024):
        edge = n.bit_length() - 1
        for driver in [0, 1, 19, 27, 31]:
            rows = [n]
            for t in range(32):
                rows.append(packed_tick(rows[-1], driver >> (t % 5) & 1))
            for T in range(16):
                for p in range(1, 17):
                    j = edge + T + p
                    assert ((rows[T] >> j) & 1, (rows[T+p] >> j) & 1) == (0, 1)
                    finite += 1
                    furthest = max(furthest, j)
    for d in range(16):
        for T in range(11):
            for p in range(1, 13):
                q = T + p
                for seed in range(16):
                    n = (seed * 2654435761 & ((1 << d) - 1)) | (1 << d)
                    n |= (seed*19423 + 1) << (d + 2*q + 1)
                    state = n
                    for t in range(q + 1):
                        if t == T:
                            before = state
                        if t < q:
                            state = packed_tick(state, seed >> (t % 4) & 1)
                    assert ((before >> (d+q)) & 1, (state >> (d+q)) & 1) == (0, 1)
                    internal += 1
    return dict(finite_front_comparisons=finite, internal_gap_comparisons=internal,
                largest_witness_position=furthest)


if __name__ == "__main__":
    print(replay())
