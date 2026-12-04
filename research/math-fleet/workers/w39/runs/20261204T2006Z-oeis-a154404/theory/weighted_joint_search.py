"""Seek a large deficit on F_(3j) while assigning at least one witness to other F_s."""

import argparse
import json
import math
import random
from pathlib import Path

import numpy as np


def run(args):
    path = Path(args.start)
    inputs = json.loads(path.read_text())
    if args.extend:
        inputs.update({p: 0 for p in args.extend.split(",") if p not in inputs})
    indices = np.arange(10080)
    evens = indices[indices % 3 == 0]
    odds = indices[indices % 3 != 0]
    rows = []
    for p, r in sorted((int(p), v) for p, v in inputs.items()):
        index = {}
        labels = []
        a, b = 0, 1
        for _ in indices:
            labels.append(index.setdefault(a, len(index)))
            a, b = b, (a + b) % p
        assert (a, b) == (0, 1)
        arr = np.array(labels)
        w = math.log(2 * p / (p + 1)) / math.log(p)
        rows.append((p, list(index), arr[evens], arr[odds], w, index.get(r, 0)))
    rng = random.Random(args.seed)
    nrng = np.random.default_rng(args.seed)
    best = [r[-1] for r in rows]
    order = list(range(len(rows)))
    best_score = -1
    for restart in range(args.restarts):
        current = best.copy()
        if restart:
            for i in rng.sample(order, k=rng.randint(2, max(3, len(rows) // 4))):
                current[i] = rng.randrange(len(rows[i][1]))
        even = np.zeros(len(evens))
        odd = np.zeros(len(odds))
        for i, (_, _, ec, oc, w, _) in enumerate(rows):
            even += w * (ec == current[i])
            odd += (oc == current[i])
        for sweep in range(args.sweeps):
            slope = rng.choice([10, 15, 25, 40, 65, 95, 155])
            modifier = rng.uniform(0.38, 0.51)
            noise_e = nrng.uniform(.75, 1.25, len(even))
            noise_o = nrng.uniform(.75, 1.25, len(odd))
            rng.shuffle(order)
            for i in order:
                _, residues, ec, oc, w, _ = rows[i]
                old = current[i]
                even -= w * (ec == old)
                odd -= (oc == old)
                # For the odd indices only the first assigned witness matters.
                eg = np.exp(-slope * even) * noise_e * -math.expm1(-slope * w)
                og = (odd == 0) * noise_o * math.exp(-slope * modifier)
                totals = np.bincount(ec, weights=eg, minlength=len(residues))
                totals += np.bincount(oc, weights=og, minlength=len(residues))
                current[i] = int(totals.argmax())
                even += w * (ec == current[i])
                odd += (oc == current[i])
            missing = np.count_nonzero(odd == 0)
            minimum = float(even.min())
            score = minimum - .012 * missing
            if score > best_score + 1e-9:
                best_score, best = score, current.copy()
                result = {str(p): vals[best[i]] for i, (p, vals, _, _, _, _) in enumerate(rows)}
                Path(args.output).write_text(json.dumps(result) + "\n")
                print(f"restart={restart} sweep={sweep} min={minimum:.9f} odd_missing={missing}", flush=True)
                if not missing and minimum > args.target:
                    return


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--start", required=True)
    parser.add_argument("--output", required=True)
    parser.add_argument("--extend")
    parser.add_argument("--seed", type=int, default=3911)
    parser.add_argument("--sweeps", type=int, default=15)
    parser.add_argument("--restarts", type=int, default=400)
    parser.add_argument("--target", type=float, default=.502)
    run(parser.parse_args())
