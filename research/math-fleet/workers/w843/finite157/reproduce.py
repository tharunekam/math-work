"""Replay the 37th-primorial profile census and its shorter-window implications."""
from hashlib import sha256
from importlib import util
from itertools import product
from pathlib import Path
import json

HERE = Path(__file__).resolve().parent
saved = json.loads((HERE / "progress.json").read_bytes())
module_spec = util.spec_from_file_location("previous_profile_plan", HERE.parent / "finite151/profile_plan.py")
prior = util.module_from_spec(module_spec)
module_spec.loader.exec_module(prior)
for name, fixed in (("seven", [2, 3, 5, 7]), ("eleven", [2, 3, 5, 7, 11])):
    plan = prior.catalogue(157, 476, fixed)
    if plan != json.loads((HERE / ("plan-" + name + ".json")).read_bytes()):
        raise ValueError("A profile, transport map or checked residue differs: " + name)

fixed = [2, 3, 5, 7, 11]
window_counts = [0] * 28
for odd_residues in product(*(range(p) for p in fixed[1:])):
    residues = (0, *odd_residues)
    residual = {n for n in range(1, 477)
                if all(n % p != r for p, r in zip(fixed, residues))}
    for extra in range(157):
        hits = [n for n in range(extra or 157, 477, 157) if n in residual]
        windows = sum(all(n <= off or off + 450 < n for n in hits) for off in range(27))
        window_counts[windows] += 1
if window_counts != saved["conditional_sliding_cases"]["counts_by_number_of_successful_windows"]:
    raise ValueError("The enumeration of translated 450-site intervals differs")

primes = [p for p in range(2, 158) if all(p % d for d in range(2, p))]
for label, row in saved["weighted_certificates"].items():
    raw = (HERE / "certificates" / (label + ".json")).read_bytes()
    if sha256(raw).hexdigest() != row["sha256"]:
        raise ValueError("Unexpected certificate bytes: " + label)
    data = json.loads(raw)
    fixed_residues = [0, *map(int, label.split("-"))]
    if (data["cutoff"], data["length"], data["profile"]) != (157, 476, fixed_residues):
        raise ValueError("Wrong finite problem: " + label)
    counts = {"splits": 0, "leaves": 0, "arms": 0, "least_margin": None,
              "max_weight": 0, "weighted_sites": 0}
    def replay(node, chosen):
        if "children" in node:
            prime = node["prime"]
            if prime not in primes or prime in chosen or len(node["children"]) != prime:
                raise ValueError("Incomplete residue disjunction")
            counts["splits"] += 1
            counts["arms"] += prime
            for residue, child in enumerate(node["children"]):
                replay(child, {**chosen, prime: residue})
            return
        weights = dict(node["sites"])
        if not weights or len(weights) != len(node["sites"]):
            raise ValueError("Repeated or missing source position")
        for n, weight in weights.items():
            if type(n) is not int or not 1 <= n <= 476 or type(weight) is not int or weight <= 0:
                raise ValueError("Incorrect integral site weights")
            if any(n % p == r for p, r in chosen.items()):
                raise ValueError("Weight on a previously covered residue")
        cost = 0
        for p in primes:
            if p in chosen:
                continue
            bins = [0] * p
            for n, weight in weights.items():
                bins[n % p] += weight
            cost += max(bins)
        margin = sum(weights.values()) - cost
        if margin < 1:
            raise ValueError("The price is not a strict separation")
        counts["leaves"] += 1
        counts["weighted_sites"] += len(weights)
        counts["max_weight"] = max(counts["max_weight"], max(weights.values()))
        previous = counts["least_margin"]
        counts["least_margin"] = margin if previous is None else min(previous, margin)
    replay(data["tree"], dict(zip(primes, fixed_residues)))
    if any(row[key] != value for key, value in counts.items()):
        raise ValueError("Different exact leaf ledger: " + label)
print(json.dumps({"source_classes": len(plan["representatives"]), "transports": len(plan["transports"]),
                  "window_covered": sum(window_counts[1:]), "remaining": window_counts[0],
                  "checked_weighted_classes": len(saved["weighted_certificates"])}))
