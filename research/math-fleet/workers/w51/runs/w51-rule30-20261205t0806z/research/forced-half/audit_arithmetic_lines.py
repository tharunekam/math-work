"""Independent scalar replay of integer-seed arithmetic progression windows."""
import json


def step(seed, b):
    return (seed >> 1) ^ (seed | (2 * seed + b))


def accepted(word, p, seed, e, h):
    for t in range(e + h):
        b = (word >> (t % p)) & 1
        following = (word >> ((t + 1) % p)) & 1
        if t >= e and b and seed % 2 == following:
            return False
        seed = step(seed, b)
    return True


def replay():
    intervals = seeds = surviving = divisions = 0
    tallies = [0] * 9
    for p in range(1, 7):
        for word in range(1, 1 << p):
            for e in range(4):
                for odd in (1, 3, 5, 11):
                    for a in (0, 17, 1234):
                        h = (word + 3 * a + e + odd) % 9
                        count = sum(accepted(word, p, a + (odd << e) * k, e, h)
                                    for k in range(1 << h))
                        whites = sum(not ((word >> (t % p)) & 1)
                                     for t in range(e, e + h))
                        assert count == 1 << whites
                        assert (count << (h // p)) <= 1 << h
                        intervals += 1
                        seeds += 1 << h
                        surviving += count
                        divisions += h // p
                        tallies[h] += 1
    return dict(periods=[1, 6], words=120, shifted_intervals=intervals,
                scalar_seed_windows=seeds, surviving_windows=surviving,
                sum_complete_periods=divisions, horizons=tallies)


if __name__ == "__main__":
    print(json.dumps(replay(), indent=2))
