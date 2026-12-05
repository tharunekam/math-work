"""Improve a cyclic cochain through exact one-bit changes in parity compatibility."""

import argparse
import json
import random
from collections import defaultdict

from cyclic_cocycle import compatible, direct_audit, prepare


def index_columns(rows):
    """Group changed orbit bits by their entire column in the local parity matrix."""
    signatures = defaultdict(int)
    for row_index, row in enumerate(rows):
        while row:
            bit = row & -row
            signatures[bit] |= 1 << row_index
            row ^= bit
    columns = defaultdict(list)
    for bit, signature in signatures.items():
        columns[signature].append(bit.bit_length() - 1)
    return columns, tuple(bit.bit_length() - 1 for bit in signatures)


def evaluate(word, records, dimension):
    value = 0
    delta = [0] * dimension
    for rows, weight, columns, nonzero in records:
        syndrome = sum(((row & word).bit_count() % 2) << i for i, row in enumerate(rows))
        if syndrome:
            for column in columns.get(syndrome, ()):
                delta[column] += weight
        else:
            value += weight
            for column in nonzero:
                delta[column] -= weight
    return value, delta


def optimize(n, k, seed, steps, restarts):
    labels, plain_records = prepare(n, k)
    records = [(basis, weight, *index_columns(basis)) for basis, weight in plain_records]
    generator = random.Random(seed)
    history = []
    best_value = None
    for restart in range(restarts):
        word = generator.getrandbits(len(labels))
        path = []
        prediction = None
        for step in range(steps + 1):
            value, delta = evaluate(word, records, len(labels))
            if prediction is not None:
                assert prediction == value
            path.append(value)
            if best_value is None or value < best_value:
                best_value, best_word = value, word
            if value == 0 or step == steps or min(delta) >= 0:
                break
            best_delta = min(delta)
            choices = [i for i, change in enumerate(delta) if change == best_delta]
            bit = generator.choice(choices)
            word ^= 1 << bit
            prediction = value + delta[bit]
        history.append(path)
        if best_value == 0:
            break
    witness = [triple for i, triple in enumerate(labels) if best_word & (1 << i)]
    count, odd = direct_audit(n, k, witness)
    assert count == best_value == compatible(plain_records, best_word)
    return {"n": n, "k": k, "seed": seed, "max_steps": steps, "restarts": restarts,
            "descent_compatible_counts": history, "compatible_k_sets": count,
            "odd_tetrahedra": odd, "one_representative_per_negative_triple_orbit": witness}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int)
    parser.add_argument("k", type=int)
    parser.add_argument("--seed", type=int, default=161)
    parser.add_argument("--steps", type=int, default=12)
    parser.add_argument("--restarts", type=int, default=3)
    args = parser.parse_args()
    print(json.dumps(optimize(args.n, args.k, args.seed, args.steps, args.restarts), indent=2))
