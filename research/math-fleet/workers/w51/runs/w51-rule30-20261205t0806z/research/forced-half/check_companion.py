"""Compare original forcing with additive adjacent-pair forcing on finite words."""
import json


def F(x):
    return (x >> 1) ^ (x | (2*x))


def check():
    paired = isolated = samples = ticks = seen = latest = 0
    for p in range(1, 8):
        for z in range(1, 1 << p):
            word = [(z >> i) & 1 for i in range(p)]
            adjacent = any(word[i] and word[(i+1) % p] for i in range(p))
            for n in range(128):
                x = y = n
                witness = difference = None
                for t in range(64):
                    b, c = word[t % p], word[(t+1) % p]
                    hit = b and x & 1 == c
                    driven = (x >> 1) ^ (x | (2*x+b))
                    assert driven ^ (F(x) ^ (b & c)) == int(hit)
                    if hit and witness is None:
                        witness = t
                    x, y = driven, F(y) ^ (b & c)
                    if x != y and difference is None:
                        difference = t+1
                    ticks += 1
                assert (witness is None) == (difference is None)
                if witness is not None:
                    assert difference == witness+1
                    latest = max(latest, witness)
                    seen += 1
                paired += adjacent
                isolated += not adjacent
                samples += 1
    return dict(periods=[1,7], width=7, horizon=64, period_word_seed_pairs=samples,
                local_step_comparisons=ticks, paired_driver_cases=paired, isolated_driver_cases=isolated,
                witness_before_horizon=seen, unresolved_at_horizon=samples-seen,
                largest_seen_first_witness=latest, first_difference_equals_first_witness_plus_one=True,
                root_proved=False)


if __name__ == "__main__":
    print(json.dumps(check(), indent=2))
