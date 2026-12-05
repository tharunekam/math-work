"""Compare every right-edge row prefix with its observed vertical trace prefix."""
from hashlib import sha256
import json
from pathlib import Path


def main():
    farthest = 192
    horizon = 2 * farthest
    state = {0}
    rows = []
    for time in range(farthest + horizon + 1):
        rows.append(state)
        state = {
            i for i in range(-time - 1, time + 2)
            if ((i - 1 in state) != ((i in state) or (i + 1 in state)))
        }

    def prefix_word(bits):
        return sum(int(bit) << i for i, bit in enumerate(bits))

    starting = [prefix_word(d-j in rows[d] for j in range(horizon+1))
                for d in range(farthest+1)]
    readings = [prefix_word(d in rows[d+r] for r in range(horizon+1))
                for d in range(farthest+1)]
    pair_count = 0
    max_first = 0
    first_by_gap = {}
    for e in range(1, farthest+1):
        for d in range(e):
            spatial = starting[d] ^ starting[e]
            temporal = readings[d] ^ readings[e]
            first_space = (spatial & -spatial).bit_length() - 1
            first_time = (temporal & -temporal).bit_length() - 1
            assert 0 < first_space == first_time <= 2*(e-d), (d, e)
            assert first_by_gap.setdefault(e-d, first_time) == first_time
            pair_count += 1
            max_first = max(max_first, first_space)

    dyadic_count = 0
    for k in range(farthest.bit_length()):
        for d in range(farthest + 1 - (1 << k)):
            assert (readings[d] ^ readings[d + (1 << k)]) % (1 << (k+1)) == 0
            dyadic_count += 1
    for gap in range(1, farthest//2+1):
        assert first_by_gap[gap] < first_by_gap[2*gap]
    source = Path(__file__).resolve().parent.parent / 'w51-rule30-20261205t0202z' / 'lean' / 'Rule30EasternFirstArrival.lean'
    print(json.dumps({
        'source_sha256': sha256(source.read_bytes()).hexdigest(),
        'max_site': farthest,
        'max_trace_age': horizon,
        'distinct_site_pairs': pair_count,
        'largest_first_mismatch_observed': max_first,
        'dyadic_prefix_comparisons': dyadic_count,
        'strict_doublings_checked': farthest//2,
        'kernel_checked': False,
    }, indent=2))


if __name__ == '__main__':
    main()
