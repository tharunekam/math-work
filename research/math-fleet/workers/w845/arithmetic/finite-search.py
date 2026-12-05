"""Exact finite sign searches for MO 151173, with independently replayed witnesses."""
import argparse
import hashlib
import json
import os
import platform
from pathlib import Path
import time

import z3


def multiply(rows, horizon, omitted=0, first=None):
    coefficients = [1] + [0] * horizon
    for k, row in enumerate(rows, 1):
        if k == omitted:
            continue
        updated = [0] * (horizon + 1)
        for j, sign in enumerate(row):
            degree = k * j
            if degree > horizon or (first is not None and degree >= first):
                break
            for m in range(degree, horizon + 1):
                updated[m] += sign * coefficients[m - degree]
        coefficients = updated
    return coefficients


def unsigned_counts(parts, horizon):
    coefficients = [1] + [0] * horizon
    for k in parts:
        for degree in range(k, horizon + 1):
            coefficients[degree] += coefficients[degree - k]
    return coefficients


def search(seed, first, horizon, mode, timeout, random_seed):
    if mode == "affine" and horizon >= 2 * first:
        raise ValueError("Affine mode requires horizon < 2 * first")
    solver = z3.SolverFor("QF_LIA")
    solver.set(timeout=round(timeout * 1000), random_seed=random_seed)
    choices = {}
    signs = []
    for k in range(1, 10):
        row = [1]
        for j in range(1, horizon // k + 1):
            if k * j < first:
                row.append(seed[k - 1][j])
            else:
                bit = z3.Bool(f"positive_{k}_{j}")
                choices[k, j] = bit
                row.append(z3.If(bit, 1, -1))
        signs.append(row)

    parity = unsigned_counts(range(1, 10), horizon)
    if first <= 1:
        solver.add(choices[1, 1])  # The symmetry x -> -x fixes this first sign.
    if mode == "affine":
        fixed = multiply(seed, horizon, first=first)
        if any(abs(c) > 1 for c in fixed[:first]):
            raise ValueError("Fixed prefix is not flat")
        cofactors = {
            k: multiply(seed, horizon - first, omitted=k, first=first)
            for k in range(1, 10)
        }
        for degree in range(first, horizon + 1):
            terms = [fixed[degree]]
            for (k, j), bit in choices.items():
                distance = degree - k * j
                if distance >= 0:
                    weight = cofactors[k][distance]
                    if weight:
                        terms.append(z3.If(bit, weight, -weight))
            value = z3.Sum(terms)
            solver.add(z3.Or(value == 1, value == -1) if parity[degree] % 2 else value == 0)
    else:
        previous = [1] + [0] * horizon
        parts = []
        for k in range(9, 0, -1):
            parts.append(k)
            bounds = unsigned_counts(parts, horizon)
            updated = [1]
            for degree in range(1, horizon + 1):
                if bounds[degree] == 0:
                    updated.append(0)
                    continue
                terms = []
                for j in range(degree // k + 1):
                    coefficient = previous[degree - k * j]
                    if isinstance(coefficient, int) and coefficient == 0:
                        continue
                    if (k, j) in choices:
                        bit = choices[k, j]
                        terms.append(z3.If(bit, coefficient, -coefficient))
                    else:
                        terms.append(signs[k - 1][j] * coefficient)
                value = z3.Int(f"product_{k}_{degree}")
                solver.add(value == z3.Sum(terms))
                if k == 1:
                    solver.add(z3.Or(value == 1, value == -1) if bounds[degree] % 2 else value == 0)
                else:
                    solver.add(value >= -bounds[degree], value <= bounds[degree])
                updated.append(value)
            previous = updated

    started = time.monotonic()
    verdict = solver.check()
    result = {
        "mode": mode, "first_unknown_degree": first, "horizon": horizon,
        "status": str(verdict), "elapsed_seconds": time.monotonic() - started,
        "z3_version": z3.get_version_string(), "random_seed": random_seed,
        "timeout_seconds": timeout, "unknown_signs": len(choices),
        "kernel_checked": False, "full_root_verdict": None,
        "statistics": str(solver.statistics()),
        "git_commit": os.environ.get("GITHUB_SHA"), "github_run": os.environ.get("GITHUB_RUN_ID"),
        "python_version": platform.python_version(),
    }
    if verdict == z3.unknown:
        result["reason_unknown"] = solver.reason_unknown()
    if verdict == z3.sat:
        model = solver.model()
        witness = []
        for k in range(1, 10):
            row = [1]
            for j in range(1, horizon // k + 1):
                if (k, j) in choices:
                    row.append(1 if z3.is_true(model.eval(choices[k, j], model_completion=True)) else -1)
                else:
                    row.append(seed[k - 1][j])
            witness.append(row)
        coefficients = multiply(witness, horizon)
        if any(abs(c) > 1 for c in coefficients):
            raise RuntimeError("Independent integer convolution rejected solver model")
        result.update(rows=witness, coefficients=coefficients, exact_replay=True)
    return result


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("request")
    arguments = parser.parse_args()
    request_path = Path(arguments.request)
    request = json.loads(request_path.read_text())
    base = request_path.parent
    output = Path("research-results")
    output.mkdir(exist_ok=True)
    results = []
    for number, experiment in enumerate(request["experiments"]):
        packet = json.loads((base / experiment["seed"]).read_text())
        result = search(packet["rows"], experiment["first"], experiment["horizon"],
                        experiment["mode"], experiment["timeout_seconds"], experiment.get("random_seed", 0))
        result["seed_file"] = experiment["seed"]
        result["seed_sha256"] = hashlib.sha256((base / experiment["seed"]).read_bytes()).hexdigest()
        result["request_sha256"] = hashlib.sha256(request_path.read_bytes()).hexdigest()
        result["search_source_sha256"] = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
        results.append(result)
        text = json.dumps(result, indent=2) + "\n"
        (output / f"experiment-{number}.json").write_text(text)
        print("W845_RESULT_BEGIN", flush=True)
        print(text, end="", flush=True)
        print("W845_RESULT_END", flush=True)
    (output / "summary.json").write_text(json.dumps(results, indent=2) + "\n")


if __name__ == "__main__":
    main()
