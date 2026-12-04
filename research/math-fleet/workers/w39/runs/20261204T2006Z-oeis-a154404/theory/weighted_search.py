"""Search for a residue assignment with large Catalan digit deficit on all F_(3j)."""

import argparse
import json
import math
import random
from pathlib import Path

import numpy as np


HERE = Path(__file__).resolve().parent
SOURCE = HERE / "gh0stblock-48-residues.json"


def table(residues, steps):
    rows = []
    for p, residue in sorted((int(k), v) for k, v in residues.items()):
        a, b = 0, 1
        index = {}
        labels = []
        for _ in range(steps):
            labels.append(index.setdefault(a, len(index)))
            for _ in range(3):
                a, b = b, (a + b) % p
        if (a, b) != (0, 1):
            continue
        weights = math.log(2 * p / (p + 1)) / math.log(p)
        rows.append((p, list(index), np.array(labels), weights, index.get(residue, 0)))
    return rows


def run(args):
    rng = random.Random(args.seed)
    nrng = np.random.default_rng(args.seed)
    source = json.loads(SOURCE.read_text())
    source.update(json.loads(Path(args.start).read_text()) if args.start else {})
    rows = table(source, args.cells)
    selected = [r[-1] for r in rows]
    scores = np.zeros(args.cells)
    for i, (_, _, labels, w, _) in enumerate(rows):
        scores += w * (labels == selected[i])
    best_min = min(scores)
    best = selected.copy()
    print(f"initial cells={args.cells} primes={len(rows)} min={best_min:.9f}", flush=True)
    order = list(range(len(rows)))
    for restart in range(args.restarts):
        if restart:
            selected = best.copy()
            for i in rng.sample(order, k=rng.randint(2, max(3, len(rows) // 4))):
                selected[i] = rng.randrange(len(rows[i][1]))
            scores[:] = 0
            for i, (_, _, labels, w, _) in enumerate(rows):
                scores += w * (labels == selected[i])
        for sweep in range(args.sweeps):
            slope = rng.choice([10, 15, 25, 40, 65, 95, 155, 230])
            factors = nrng.uniform(0.75, 1.25, args.cells)
            rng.shuffle(order)
            for i in order:
                _, residues, labels, w, _ = rows[i]
                old = selected[i]
                scores -= w * (labels == old)
                # The exponential gain from adding w is a constant multiple of
                # exp(-slope * current_weight); the constant is common to choices.
                gain = np.exp(-slope * scores) * factors
                totals = np.bincount(labels, weights=gain, minlength=len(residues))
                selected[i] = int(totals.argmax())
                scores += w * (labels == selected[i])
            current = float(scores.min())
            if current > best_min + 1e-9:
                best_min, best = current, selected.copy()
                result = {str(p): values[best[i]] for i, (p, values, _, _, _) in enumerate(rows)}
                Path(args.output).write_text(json.dumps(result) + "\n")
                print(f"restart={restart} sweep={sweep} min={best_min:.9f} below_half={sum(scores<=0.5)}", flush=True)
                if best_min > args.target:
                    return


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--seed", type=int, default=3901)
    parser.add_argument("--cells", type=int, default=3360)
    parser.add_argument("--restarts", type=int, default=400)
    parser.add_argument("--sweeps", type=int, default=16)
    parser.add_argument("--target", type=float, default=0.5)
    parser.add_argument("--start")
    parser.add_argument("--output", required=True)
    run(parser.parse_args())
