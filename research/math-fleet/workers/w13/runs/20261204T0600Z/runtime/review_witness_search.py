#!/usr/bin/env python3
"""Independent stdlib replay of the archived bounded Erdos 647 search.

Does not import the search implementation or NumPy/SymPy, call a factorizer,
or use any probable-prime result to accept a rejection certificate.
"""

from __future__ import annotations

import collections
import datetime
import gzip
import hashlib
import json
import math
from pathlib import Path
import platform
import sys
import time


SOURCE_SHA = "8b1a9db412a519fe28b948391443e56b2f8a7c88125ae7a07c16c112279243c0"
W = 360360
N = 1 << 24
T0 = 2775002775002775003
SHIFTS = (1, 2, 3, 4, 6, 12, 8, 24)


def require(condition: bool, message: str) -> None:
    if not condition:
        raise RuntimeError(message)


def sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def read_json(path: Path):
    return json.loads(path.read_text())


def small_divisors(n: int) -> list[int]:
    result = set()
    for a in range(1, math.isqrt(n) + 1):
        if n % a == 0:
            result.add(a)
            result.add(n // a)
    return sorted(result)


def trial_prime(n: int) -> bool:
    return n >= 2 and all(n % d for d in range(2, math.isqrt(n) + 1))


def expected_forms(t: int) -> tuple[str, dict[int, tuple[int, int]]]:
    n = W * t
    if t % 2 == 0:
        q, remainder = divmod(n, 24)
        require(remainder == 0, "Even branch has nonintegral parameter")
        q -= 1
        return "even_t", {
            1: (1, 24 * q + 23), 2: (2, 12 * q + 11),
            3: (3, 8 * q + 7), 4: (4, 6 * q + 5),
            6: (6, 4 * q + 3), 8: (8, 3 * q + 2),
            12: (12, 2 * q + 1), 24: (24, q),
        }
    require(t % 8 == 3, "Fixed-rejected residue survived")
    q, remainder = divmod(n - 24, 96)
    require(remainder == 0, "Odd branch has nonintegral parameter")
    require(q % 2 == 1 and q % 3 == 2, "Odd parameter residue mismatch")
    return "odd_t_3_mod_8", {
        1: (1, 96 * q + 23), 2: (2, 48 * q + 11),
        3: (3, 32 * q + 7), 4: (4, 24 * q + 5),
        6: (6, 16 * q + 3), 8: (16, 6 * q + 1),
        12: (12, 8 * q + 1), 24: (96, q),
    }


def main() -> None:
    started = time.monotonic()
    root = Path(__file__).resolve().parent.parent
    source = root / "analysis/search/run_search.py"
    output = root / "analysis/search/run_10e24_2p24"
    require(sha(source) == SOURCE_SHA, "Search source hash mismatch")
    request = read_json(output / "request.json")
    receipt = read_json(output / "receipt.json")
    summary = read_json(output / "summary.json")
    hashes = {}
    for line in (output / "SHA256SUMS").read_text().splitlines():
        digest, name = line.split("  ", 1)
        require(Path(name).name == name and name not in hashes, "Unsafe manifest name")
        require(sha(output / name) == digest, f"Manifest mismatch: {name}")
        hashes[name] = digest
    require(set(hashes) == {p.name for p in output.iterdir() if p.is_file() and p.name != "SHA256SUMS"}, "Manifest does not cover exact output set")
    require(request["source_sha256"] == receipt["source_sha256"] == SOURCE_SHA, "Source binding mismatch")
    require(receipt["exit_code"] == 0 and receipt["source_unchanged"] is True, "Execution receipt not successful")
    require(receipt["argv"][1:] == [str(source), "--output-dir", str(output)], "Execution arguments mismatch")
    require((10**24 + W - 1) // W == T0, "Wrong initial multiplier")
    bounds = {"t_start": T0, "t_end_inclusive": T0 + N - 1, "n_min": W * T0, "n_max": W * (T0 + N - 1)}
    for name, value in bounds.items():
        require(int(request[name]) == int(summary[name]) == value, f"Wrong {name}")
    require(request["W"] == W and request["candidate_count"] == summary["candidate_count"] == N, "Sample size mismatch")
    require(request["shifts_in_order"] == list(SHIFTS), "Shift order mismatch")
    require(request["prime_bound"] == 65536, "Unexpected modulus cap")
    require(summary["formal_lean_verified"] is False and summary["full_root_proved"] is False, "Overstated proof scope")

    alive = bytearray([1]) * N
    stages = []

    def erase_residue(modulus: int, residue: int) -> int:
        first = (residue - T0) % modulus
        length = max(0, (N - 1 - first) // modulus + 1)
        count = alive[first::modulus].count(1)
        alive[first::modulus] = bytes(length)
        return count

    fixed = read_json(output / "fixed_rules.json")
    require(len(fixed) == 2, "Wrong fixed-rule count")
    for rule, expected in zip(fixed, ((4, 1, 8, 32), (8, 7, 24, 192)), strict=True):
        modulus, residue, k, f = expected
        require(tuple(rule[x] for x in ("modulus", "residue", "shift", "known_divisor")) == expected, "Fixed rule changed")
        require((W * residue - k) % f == 0 and W * modulus % f == 0, "Fixed divisibility failed")
        ds = small_divisors(f)
        require(rule["seed_divisors"] == ds, "Fixed divisor seed mismatch")
        require(f * f < bounds["n_min"] - k and 2 * len(ds) > k + 2, "Fixed pairing bounds failed")
        require(rule["paired_lower_bound"] == 2 * len(ds) and rule["budget"] == k + 2, "Fixed bound metadata mismatch")
        cleared = erase_residue(modulus, residue)
        require(cleared == rule["new_rejections"], "Fixed first-rejection count mismatch")
        stages.append({"stage": f"fixed_t_{residue}_mod_{modulus}", "new_rejections": cleared, "remaining": alive.count(1)})
    require([x["new_rejections"] for x in stages] == [4194304, 2097152], "Unexpected fixed branch sizes")

    # Trial division supplies an independent check of the rule-list provenance;
    # the divisor certificate itself needs only p>1 and gcd(p,W)=1.
    moduli = [p for p in range(2, 65537) if math.gcd(p, W) == 1 and trial_prime(p)]
    require(len(moduli) == request["test_modulus_count"], "Modulus count mismatch")
    require(max(moduli) == request["largest_test_modulus"], "Actual largest modulus mismatch")
    cutoff_left, cutoff_right = (24 * max(moduli)) ** 2, bounds["n_min"] - 24
    require(cutoff_left < cutoff_right, "Strict global square cutoff failed")
    require(request["uniform_square_cutoff"] == {"left": str(cutoff_left), "right": str(cutoff_right), "strict": True}, "Square-bound metadata mismatch")
    with gzip.open(output / "sieve_rules.jsonl.gz", "rt") as stream:
        rules = [json.loads(line) for line in stream]
    require(len(rules) == len(moduli) * len(SHIFTS) == summary["sieve_rule_count"], "Rule count mismatch")
    rule_index = 0
    for k in SHIFTS:
        require(W % k == 0, "Uniform seed base does not divide wheel")
        ds = small_divisors(k)
        require(request["shift_margins"][str(k)] == {"tau_k": len(ds), "lower_bound": 4 * len(ds), "budget": k + 2}, "Shift margin metadata mismatch")
        require(4 * len(ds) > k + 2, "Insufficient uniform divisor margin")
        removed = 0
        for p in moduli:
            rp, rk, residue, reported = rules[rule_index]
            rule_index += 1
            require((rp, rk) == (p, k), "Rule order mismatch")
            require(0 <= residue < p and (W * residue - k) % p == 0, "Invalid congruence residue")
            seeds = ds + [p * d for d in ds]
            require(len(set(seeds)) == 2 * len(ds), "Seed sets intersect")
            require(max(seeds) <= k * p and (k * p) ** 2 < bounds["n_min"] - k, "Seed strict square cutoff failed")
            require(all(k * p % d == 0 for d in seeds), "Invalid uniform seed divisor")
            cleared = erase_residue(p, residue)
            require(cleared == reported, f"First-rejection mismatch at rule {rule_index}")
            removed += cleared
        stages.append({"stage": f"small_moduli_shift_{k}", "new_rejections": removed, "remaining": alive.count(1)})
    require(stages == summary["stages"] == read_json(output / "stages.json"), "Stage reconstruction mismatch")
    indices = [i for i, bit in enumerate(alive) if bit]
    expected_survivors = [{"index": i, "t": str(T0 + i), "n": str(W * (T0 + i))} for i in indices]
    require(read_json(output / "sieve_survivors.json") == expected_survivors, "Exact survivor list mismatch")

    records = [json.loads(line) for line in (output / "candidate_records.jsonl").read_text().splitlines()]
    require([r["index"] for r in records] == indices, "Post-sieve records do not partition survivors")
    shift_counts = collections.Counter()
    branch_counts = collections.Counter()
    total_checked_divisors = 0
    for record, survivor in zip(records, expected_survivors, strict=True):
        require(all(record[key] == value for key, value in survivor.items()), "Candidate endpoint mismatch")
        t, n = int(record["t"]), int(record["n"])
        branch, forms = expected_forms(t)
        require(record["branch"] == branch, "Candidate branch mismatch")
        branch_counts[branch] += 1
        tests = record["exploratory_cofactor_tests"]
        require(set(tests) == {str(k) for k in SHIFTS}, "Missing exploratory form")
        for k, (base, q) in forms.items():
            require(base * q == n - k and q > 1 and math.gcd(base, q) == 1, "Invalid explicit affine form")
            require(tests[str(k)]["base"] == base and int(tests[str(k)]["cofactor"]) == q, "Stored cofactor mismatch")
            require(tests[str(k)]["primality_certified"] is False, "Probable prime relabeled as certified")
            # Deliberately do not inspect the probable-prime Boolean.
        require(record["status"] == "EXACTLY_REJECTED", "Unresolved post-sieve candidate")
        cert = record["certificate"]
        require(cert["kind"] == "EXPLICIT_DIVISORS", "Wrong certificate kind")
        k = cert["shift"]
        require(k in forms, "Unreviewed shift")
        base, q = forms[k]
        m, d = n - k, int(cert["proper_divisor"])
        require(cert["base"] == base and int(cert["cofactor"]) == q and int(cert["predecessor"]) == m, "Certificate factorization mismatch")
        require(1 < d < q and q % d == 0, "Invalid proper divisor")
        divs = [int(x) for x in cert["divisors"]]
        require(divs == sorted(set(divs)), "Duplicate or unsorted divisor entries")
        require(all(x > 0 and m % x == 0 for x in divs), "Listed value is not a positive divisor")
        require(len(divs) == cert["divisor_count"] > k + 2 == cert["budget"], "Divisor count does not strictly violate budget")
        expected_divs = sorted({a * h for a in small_divisors(base) for h in {1, d, q // d, q}})
        require(divs == expected_divs, "Direct seed generation mismatch")
        shift_counts[k] += 1
        total_checked_divisors += len(divs)
    rejected_by_rules = sum(stage["new_rejections"] for stage in stages)
    require(rejected_by_rules + len(records) == N, "Overall coverage gap")
    require(summary["fixed_class_rejections"] == sum(x["new_rejections"] for x in stages[:2]), "Fixed total mismatch")
    require(summary["congruence_rejections_including_fixed"] == rejected_by_rules, "Sieve total mismatch")
    require(summary["sieve_survivors"] == summary["explicit_divisor_rejections"] == len(records), "Final count mismatch")
    require(summary["unresolved_survivors"] == summary["all_eight_probable_prime_uncertified"] == 0, "Unexpected residual status")
    require(read_json(output / "remaining_candidates.json") == [], "Remaining list nonempty")
    require(summary["status"] == "SAMPLED_INTERVAL_ALL_REJECTED_BY_EXACT_ARITHMETIC", "Incorrect result status")
    require(sha(source) == SOURCE_SHA, "Source changed during review")

    result = {
        "status": "PASS_EXACT_ARITHMETIC_REPLAY_NOT_LEAN",
        "reviewer": "/root/local_toolchain",
        "completed_at": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "elapsed_seconds": time.monotonic() - started,
        "argv": [sys.executable, str(Path(__file__).resolve())],
        "python_version": platform.python_version(),
        "review_script_sha256": sha(Path(__file__).resolve()),
        "source_sha256": SOURCE_SHA,
        "manifest_sha256": sha(output / "SHA256SUMS"),
        "output_hashes": hashes,
        "sample": {"wheel": W, "multipliers": N, **{k: str(v) for k, v in bounds.items()}},
        "independently_checked_moduli": len(moduli),
        "independently_replayed_rules": len(rules),
        "first_rejection_stages": stages,
        "congruence_rejections_including_fixed": rejected_by_rules,
        "exact_survivors": len(records),
        "explicit_divisor_rejections": len(records),
        "positive_divisors_individually_checked": total_checked_divisors,
        "explicit_rejection_shift_counts": dict(sorted(shift_counts.items())),
        "survivor_branch_counts": dict(sorted(branch_counts.items())),
        "unresolved": 0,
        "factorization_or_primality_calls": 0,
        "probable_prime_labels_used_for_rejection": False,
        "formal_lean_verified": False,
        "full_root_proved": False,
        "scope": "Exactly the specified 2^24 multiples of 360360; no global exclusion.",
    }
    target = Path(__file__).with_name("WITNESS_SEARCH_REVIEW.json")
    target.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print(json.dumps({key: result[key] for key in ("status", "independently_replayed_rules", "exact_survivors", "explicit_divisor_rejections", "unresolved", "elapsed_seconds")}, sort_keys=True))


if __name__ == "__main__":
    main()
