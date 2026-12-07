"""Compute and check sharp single-row temporal return fractions for Rule 30."""
from array import array
from hashlib import sha256
import json


# Each tuple gives a lower bound p/q and a finite seed attaining that bound.
CASES = [
    (1, 3, "1"), (1, 3, "1"), (1, 2, "111"), (1, 2, "1"),
    (4, 7, "11010010101111"), (3, 5, "1"), (2, 3, "110111"),
    (2, 3, "10011100001"), (3, 4, "11100101111"),
]


def finite_seed(seed, horizon):
    row = {i for i, bit in enumerate(seed) if bit == "1"}
    earlier = set()
    for _ in range(horizon):
        earlier.update(row)
        row = {i for i in range(min(row) - 1, max(row) + 2)
               if ((i - 1 in row) ^ ((i in row) or (i + 1 in row)))}
    return len(row & earlier), len(row)


def edge_reward(word, horizon, numerator, denominator):
    # Bit zero is westernmost. After one update the output's bit zero
    # represents the former bit one's spatial position.
    earlier = False
    for age in range(horizon):
        earlier |= bool(word & (1 << (horizon - age)))
        word ^= (word >> 1) | (word >> 2)
    final_black = word & 1
    return numerator * final_black - denominator * (final_black and earlier)


def certify(horizon, numerator, denominator, seed):
    states = 1 << (2 * horizon)
    reward = array("b", (edge_reward(i, horizon, numerator, denominator)
                         for i in range(2 * states)))
    # State s contains 2h consecutive bits. Its two successors drop the westernmost
    # bit and append one free eastern bit. The potential is a longest path reward.
    value = bytearray(states)
    for rounds in range(1, 201):
        updated = bytearray(max(0, value[s >> 1] + reward[s],
                                value[(s + states) >> 1] + reward[s + states])
                            for s in range(states))
        if updated == value:
            break
        value = updated
    else:
        raise RuntimeError(f"no fixed point at horizon {horizon}")

    # This final exhaustive verification alone suffices for the lower bound.
    # The inference is telescoping these edge inequalities from white to white.
    for word, cost in enumerate(reward):
        if value[word >> 1] + cost > value[word % states]:
            raise ValueError(f"bad edge at horizon {horizon}, word {word}")
    earlier, population = finite_seed(seed, horizon)
    if population == 0 or denominator * earlier != numerator * population:
        raise ValueError(f"seed fails to attain {numerator}/{denominator}")
    return {
        "horizon": horizon, "fraction": [numerator, denominator], "states": states,
        "edges_verified": 2 * states, "rounds_including_last_check": rounds,
        "max_potential": max(value), "potential_sha256": sha256(value).hexdigest(),
        "finite_witness_west_to_east": seed, "returning": earlier,
        "terminal_black": population,
    }


if __name__ == "__main__":
    rows = [certify(horizon, *case) for horizon, case in enumerate(CASES, 1)]
    print(json.dumps(rows, indent=2))
