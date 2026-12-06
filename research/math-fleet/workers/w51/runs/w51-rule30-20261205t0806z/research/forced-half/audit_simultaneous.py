"""Choose and independently re-simulate the finite common Rule 30 seeds."""
import json


def observe(word, period, seed, t):
    for j in range(t):
        seed = (seed >> 1) ^ (seed | (2 * seed + ((word >> (j % period)) & 1)))
    return seed & 1


def replay():
    rows = []
    chosen = rechecked = 0
    for maximum in range(1, 6):
        drivers = [(p, z) for p in range(1, maximum + 1) for z in range(1, 1 << p)]
        for a, e, odd in ((0, 0, 1), (17, 2, 3), (1234, 3, 11)):
            h = maximum * len(drivers)
            k = 0
            q = odd << e
            for j in range(h):
                p, z = drivers[j // maximum]
                t = e + j
                if observe(z, p, a + q * k, t) != (z >> ((t + 1) % p)) & 1:
                    k += 1 << j
                chosen += 1
            assert k < 1 << h
            seed = a + q * k
            for i, (p, z) in enumerate(drivers):
                seen_black = False
                for j in range(maximum):
                    t = e + i * maximum + j
                    assert observe(z, p, seed, t) == (z >> ((t + 1) % p)) & 1
                    seen_black |= bool((z >> (t % p)) & 1)
                    rechecked += 1
                assert seen_black
            rows.append(dict(largest_period=maximum, drivers=len(drivers), a=a,
                             e=e, odd=odd, h=h, index_hex=format(k, "x"),
                             seed_hex=format(seed, "x")))
    return dict(independent_replay="Scalar temporal dynamics; chosen index rechecked from the initial seed for every driver and every prescribed age.",
                chosen_observations=chosen, rechecked_observations=rechecked, rows=rows)


if __name__ == "__main__":
    print(json.dumps(replay(), indent=2))
