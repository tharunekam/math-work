"""Independent modular-mask replay of the finite A265733 bound."""
from collections import Counter
from csv import DictReader
from hashlib import sha256
from json import dumps
from math import isqrt, prod
from pathlib import Path

directory = Path(__file__).resolve().parent
baseline = directory.parents[1] / "w07-next" / "certificate-counts.csv"
old_modulus = 7010469897851959709466739443
digits = [0, *range(2, 10)]
primes = [
    p for p in range(2, 282)
    if all(p % d for d in range(2, isqrt(p) + 1))
]
old_primes = [p for p in primes if old_modulus % p == 0]
assert prod(old_primes) == old_modulus
# powers[p][r] has bit i set exactly when 10^i = r (mod p), i <= 718.
powers = {}
for p in primes:
    positions = [0] * p
    residue = 1
    for i in range(719):
        positions[residue] |= 1 << i
        residue = 10 * residue % p
    powers[p] = positions

records = []
restricted_fail = {}
for n in range(4, 720):
    rep = (10**n - 1) // 9
    initial = (1 << n) - 1
    live = {d: initial for d in digits}
    live_old = dict(live)
    live_without_two_five = dict(live)
    count_restricted_251 = None
    counts = {}
    for p in primes:
        for d in digits:
            diff = (d - 1) % p
            if diff:
                bad = powers[p][-rep * pow(diff, -1, p) % p]
            else:
                bad = initial if rep % p == 0 else 0
            live[d] &= ~bad
            if p not in (2, 5):
                live_without_two_five[d] &= ~bad
            if p in old_primes:
                live_old[d] &= ~bad
        if p == 251:
            count_restricted_251 = 1 + sum(v.bit_count() for v in live_without_two_five.values())
        counts[p] = 1 + sum(value.bit_count() for value in live.values())
    for c in (251, 281):
        assert counts[c] <= 4 * n, (n,c,counts[c],4*n)
    old = 1 + sum(value.bit_count() for value in live_old.values())
    first = next(p for p in primes if counts[p] <= 4 * n)
    if count_restricted_251 > 4 * n:
        restricted_fail[n] = count_restricted_251
    records.append((n, first, counts[241], counts[251], counts[281], old))

# Comparison occurs only after constructing the complete independent array.
with baseline.open() as f:
    original = list(DictReader(f))
assert len(records) == len(original) == 716
for (n, first, _, _, at_281, _), row in zip(records, original, strict=True):
    assert n == int(row["n"])
    assert first == int(row["first_sufficient_prime"])
    assert at_281 == int(row["survivors_including_repunit_at_281"])

def as_table(r):
    n, first, at_241, at_251, at_281, old = r
    return dict(n=n, first_cutoff=first, sieve_241=at_241, sieve_251=at_251,
                sieve_281=at_281, old_sieve=old, target=4*n)

residual = [r[0] for r in records if 4*r[0] < r[5]]
most_constrained = min(4*n-c for n, _, _, c, _, _ in records)
report = {
    "target": "oeis-a265733.R1.H1",
    "failures_omitting_2_and_5_at_251": restricted_fail, "interval_inclusive": [4, 719],
    "evaluated_lengths": len(records), "number_of_digits": 9,
    "digit_values": digits, "maximum_position": 718,
    "sieve_251_primes": [p for p in primes if p<=251],
    "sieve_251_prime_product": str(prod(p for p in primes if p<=251)),
    "sieve_251_all_lengths_pass": True,
    "sieve_251_smallest_slack": most_constrained,
    "sieve_251_smallest_slack_lengths": [n for n,_,_,c,_,_ in records if 4*n-c==most_constrained],
    "all_failures_at_241": [as_table(r) for r in records if r[2]>4*r[0]],
    "old_sieve_residual_count": len(residual),
    "old_sieve_residual_lengths": residual,
    "old_modulus_factors": old_primes,
    "select_rows": [as_table(r) for r in records if r[0] in (4,5,6,420,719)],
    "statistics_of_first_sufficient_cutoff": dict(sorted(Counter(r[1] for r in records).items())),
    "comparison_csv_sha256": sha256(baseline.read_bytes()).hexdigest(),
    "all_716_csv_n_cutoff_and_281_counts_agree": True,
    "statement_blob": "b9c52701f2e2e3a2115724ef887cbef881409c39",
    "reduction_blob": "98999fa5c80049f5c64c68126e25370ff4d65bf1",
    "review_method": "trial division for primes; bitsets for exponents of 10 at each residue; direct repunit quotient; inverse of d-1 mod each allowed prime plus a zero case; unconditional all-ones candidate.",
}
(directory / "independent-replay.json").write_text(dumps(report, indent=2)+"\n")
print(dumps({k:v for k,v in report.items() if k not in (
    "old_sieve_residual_lengths", "sieve_251_primes", "statistics_of_first_sufficient_cutoff")}, indent=2))
