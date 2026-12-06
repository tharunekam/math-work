"""Compare zero runs with dyadic divisibility and record finite visit counts."""
import json
from check_forced_half import packed_tick


def replay():
    pairs = 0
    visits, maxima = [0]*10, [0]*10
    for n in range(4096):
        state, bits, early = n, [], []
        first = [None]*10
        for t in range(1001):
            bits.append(state & 1)
            if t <= 48:
                early.append(state)
            for d in range(1, 11):
                if first[d-1] is None and state % (1 << d) == 0:
                    first[d-1] = t
            state = packed_tick(state, 0)
        for a in range(49):
            for d in range(21):
                assert (not any(bits[a:a+d])) == (early[a] % (1 << d) == 0)
                pairs += 1
        for d, t in enumerate(first):
            if t is not None:
                visits[d] += 1
                maxima[d] = max(maxima[d], t)
    return dict(seeds=4096, checked_blocks=pairs, initial_ages=[0,48], block_lengths=[0,20],
                search_horizon=1000, dyadic_depths=[1,10], seeds_visiting=visits,
                latest_first_observed_visit=maxima)


if __name__ == "__main__":
    print(json.dumps(replay(), indent=2))
