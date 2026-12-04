"""Verify the all-shift six-prime budgets at the eight-certified-cofactor endpoint."""

from hashlib import sha256
import json
from math import prod
from pathlib import Path

import verify_candidate_eight_pratt


HERE = Path(__file__).resolve()
PRIMES = (2, 3, 5, 7, 11, 13)


def maximum_tau(bound, primes):
    """Return the largest divisor count and the smallest attaining smooth integer."""
    if len(primes) == 1:
        power, tau = 1, 1
        while power <= bound // primes[0]:
            power *= primes[0]
            tau += 1
        return tau, power
    best_tau, best_m = 0, 1
    power, e = 1, 0
    while power <= bound:
        sub_tau, sub_m = maximum_tau(bound // power, primes[1:])
        tau, m = (e + 1) * sub_tau, power * sub_m
        if tau > best_tau or (tau == best_tau and m < best_m):
            best_tau, best_m = tau, m
        power *= primes[0]
        e += 1
    return best_tau, best_m


def valuations(m):
    exponents = []
    for q in PRIMES:
        e = 0
        while m % q == 0:
            m //= q
            e += 1
        exponents.append(e)
    return exponents


def run():
    old_receipt = HERE.with_name("candidate_eight_pratt_receipt.json").read_bytes()
    joint = verify_candidate_eight_pratt.run()
    if json.loads(old_receipt) != joint:
        raise ValueError("could not independently reproduce the certified form receipt")
    n = int(joint["endpoint"])
    maximum, witness = maximum_tau(n - 1, PRIMES)
    witness_exponents = valuations(witness)
    if not (witness < n and witness == prod(q**e for q, e in zip(PRIMES, witness_exponents))
            and maximum == prod(e+1 for e in witness_exponents)):
        raise ValueError("inconsistent maximizing witness")
    tail_start = 2 * maximum - 2
    if not 1 < tail_start < n:
        raise ValueError("unexpected prefix range")
    digest = sha256()
    tight = []
    for k in range(1, tail_start):
        tau = prod(e+1 for e in valuations(n-k))
        digest.update(tau.to_bytes(8, "big"))
        if 2 * tau > k + 2:
            raise ValueError(f"smooth budget violated at shift {k}")
        if 2 * tau == k + 2:
            tight.append(k)
    return {
        "result": "PASS", "endpoint": str(n), "alphabet": PRIMES,
        "source_sha256": sha256(HERE.read_bytes()).hexdigest(),
        "replayed_eight_prime_receipt_sha256": sha256(old_receipt).hexdigest(),
        "replayed_prime_certificate_sha256": joint["certificate_sha256"],
        "replayed_prime_node_count": joint["prime_nodes_including_two"],
        "replayed_eight_actual_tau": [row["tau_n_minus_k"] for row in joint["shifts"]],
        "first_failing_actual_shift": 5,
        "six_prime_maximum_tau_over_1_through_n_minus_1": maximum,
        "smallest_attaining_smooth_integer": str(witness),
        "attaining_exponents_in_alphabet_order": witness_exponents,
        "direct_prefix_first": 1, "direct_prefix_last": tail_start - 1,
        "direct_prefix_size": tail_start - 1, "tight_direct_shifts": tight,
        "direct_tau_sequence_sha256_uint64_big_endian": digest.hexdigest(),
        "uniform_tail_first": tail_start, "uniform_tail_last": str(n - 1),
        "uniform_tail_left_bound": 2 * maximum,
    }


if __name__ == "__main__":
    print(json.dumps(run(), sort_keys=True, indent=2))
