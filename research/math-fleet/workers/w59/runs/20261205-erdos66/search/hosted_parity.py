"""Search the exact denominator-two relaxation of the H4383 finite row problem."""
import argparse
import hashlib
import json
import random
import subprocess
import time
from pathlib import Path

from ortools.sat.python import cp_model

import search
from verify_half_integral import check

HORIZON = 4383
FIRST_ROW = 64
MIN_VARIABLE = (HORIZON + 1) // 2
REFERENCE = Path("intermediate/horizon-4382.json")
BASE = Path("relaxations/horizon-4383-half-integral.json")
SOURCE = Path(__file__).resolve().parent


def read_json(path):
    return json.loads(path.read_text())


def write_json(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(data, sort_keys=True, indent=2) + "\n")


def coefficients(reference, certificate):
    full = (set(reference) - set(certificate["remove_full"])) | set(certificate["add_full"])
    return {**{j: 2 for j in full}, **{j: 1 for j in certificate["half"]}}


def square(values, horizon=HORIZON):
    rows = [0] * horizon
    items = sorted(values.items())
    for a, v in items:
        for b, w in items:
            if a + b >= horizon:
                break
            rows[a + b] += v * w
    return rows


def fit(values, domain, optional_halves, limit, seconds, seed, workers):
    if min(domain, default=MIN_VARIABLE) < MIN_VARIABLE or max(domain, default=0) >= HORIZON:
        raise ValueError("the domain includes a nonlinear or out-of-range coordinate")
    fixed = {j: v for j, v in values.items() if j not in domain}
    frozen_halves = sum(v == 1 for v in fixed.values())
    if frozen_halves > limit:
        return None, "INFEASIBLE_MARGIN"
    model = cp_model.CpModel()
    contributions = [[] for _ in range(HORIZON)]
    binary, half = {}, {}
    small = sorted(j for j, v in fixed.items() if j < MIN_VARIABLE and v == 2)
    if any(v != 2 for j, v in fixed.items() if j < MIN_VARIABLE):
        raise ValueError("fractional low summand")
    for j in sorted(domain):
        b = binary[j] = model.NewBoolVar(f"full_{j}")
        model.AddHint(b, int(values.get(j) == 2))
        term = 2 * b
        if j in optional_halves:
            f = half[j] = model.NewBoolVar(f"half_{j}")
            model.Add(b + f <= 1)
            model.AddHint(f, int(values.get(j) == 1))
            term += f
        for a in small:
            if a + j >= HORIZON:
                break
            contributions[a + j].append(term)
    model.Add(sum(half.values()) + frozen_halves <= limit)
    model.Minimize(sum(half.values()))
    # 4*r is the square of the doubled memberships. Each variable trit paired
    # with a fixed full summand contributes 4 times that trit, in both orders.
    base4 = square(fixed)
    for n in range(FIRST_ROW, HORIZON):
        lo, hi = search.interval(n)
        lower = (4 * lo - base4[n] + 3) // 4
        upper = (4 * hi - base4[n]) // 4
        cols = contributions[n]
        if not cols:
            if lower > 0 or upper < 0:
                return None, "FROZEN_ROW"
            continue
        total = sum(cols)
        if lower > 0:
            model.Add(total >= lower)
        if upper < 2 * len(cols):
            model.Add(total <= upper)
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = seconds
    solver.parameters.num_search_workers = workers
    solver.parameters.random_seed = seed % 2147483647
    status = solver.Solve(model)
    if status == cp_model.MODEL_INVALID:
        raise RuntimeError(solver.ResponseStats())
    if status not in (cp_model.FEASIBLE, cp_model.OPTIMAL):
        return None, solver.StatusName(status)
    restored = dict(fixed)
    for j in sorted(domain):
        v = 2 * solver.Value(binary[j]) + (solver.Value(half[j]) if j in half else 0)
        if v:
            restored[j] = v
    return restored, solver.StatusName(status)


def sample_domain(values, donors, trial, rng):
    cutoff = rng.choice((2520, 3100, 3450, 3600, 3710, 3790, 3860))
    odds = {j for j, v in values.items() if v == 1}
    full = {j for j, v in values.items() if v == 2}
    small = sorted(j for j in full if j < MIN_VARIABLE)
    near = dict(values)
    chosen = sorted(odds)[trial % len(odds)]
    near[chosen] = rng.choice((0, 2))
    affected = square(near)
    bad = [n for n in range(FIRST_ROW, HORIZON)
           if not 4 * search.interval(n)[0] <= affected[n] <= 4 * search.interval(n)[1]]
    domain = set(odds)
    for n in bad:
        lower = affected[n] < 4 * search.interval(n)[0]
        candidates = [n - a for a in small
                      if n - a >= cutoff and (n - a not in full if lower else n - a in full)]
        domain.update(rng.sample(candidates, min(rng.choice((12, 24, 60)), len(candidates))))
    for donor in rng.sample(donors, rng.randint(1, min(4, len(donors)))):
        domain.update(j for j in full ^ donor if j >= cutoff)
    live = sorted(j for j in full if j >= cutoff)
    domain.update(rng.sample(live, min(len(live), rng.randint(16, 54))))
    width = rng.choice((30, 75, 150, 280))
    domain.update(rng.sample(range(cutoff, HORIZON), min(width, HORIZON - cutoff)))
    if trial % 9 == 0:
        domain.update(range(max(cutoff, rng.choice((3530, 3730, 3850))), HORIZON))
    if trial % 4 == 0:
        possible = odds - {chosen}
    elif trial % 4 == 1:
        possible = set(odds)
    else:
        extra = sorted(domain - odds)
        possible = odds | set(rng.sample(extra, min(len(extra), rng.choice((8, 20, 50, 110)))))
    return domain, possible


def specification(reference_path, values, seed, trial):
    ref = set(read_json(reference_path)["elements"])
    full = {j for j, v in values.items() if v == 2}
    return dict(schema=1, kind="half-integral-membership", target=search.TARGET,
                first_row=FIRST_ROW, horizon=HORIZON, denominator=2,
                reference_sha256=hashlib.sha256(reference_path.read_bytes()).hexdigest(),
                remove_full=sorted(ref - full), add_full=sorted(full - ref),
                half=sorted(j for j, v in values.items() if v == 1),
                generation=dict(method="CP-SAT", seed=seed, trial=trial))


def best_point(area):
    candidates = [area / BASE, *(area / "relaxations").glob("horizon-4383-half-integral-*.json")]
    path = min(candidates, key=lambda p: len(read_json(p)["half"]))
    check(area / REFERENCE, path, original_core=path == area / BASE)
    return path


def publish_fraction(payload):
    import experiment
    count = len(payload["half"])
    for attempt in range(4):
        experiment.refresh()
        current = experiment.checkout / experiment.area
        if experiment.horizon(experiment.best_global()) >= HORIZON:
            return False
        if count >= len(read_json(best_point(current))["half"]):
            return False
        path = current / "relaxations" / f"horizon-4383-half-integral-{count:02d}.json"
        receipt = current.parent / "receipts" / f"h4383-half-integral-{count:02d}.json"
        write_json(path, payload)
        verified = check(current / REFERENCE, path, original_core=False)
        verified["certificate_sha256"] = hashlib.sha256(path.read_bytes()).hexdigest()
        write_json(receipt, verified)
        experiment.git("add", "--", str(path.relative_to(experiment.checkout)),
                       str(receipt.relative_to(experiment.checkout)))
        experiment.git("commit", "-m", f"Erdos66: verify {count} half memberships on 4319 rows; root 1 sorry")
        try:
            experiment.git("push", "origin", f"HEAD:refs/heads/{experiment.branch}")
            return True
        except subprocess.CalledProcessError:
            if attempt == 3:
                raise
            time.sleep(2 ** attempt)


def boolean_rounding(values):
    odds = sorted(j for j, v in values.items() if v == 1)
    full = {j: 1 for j, v in values.items() if v == 2}
    if any(j < MIN_VARIABLE for j in odds):
        raise ValueError("nonlinear rounding domain")
    # Start with every fractional coordinate down. Gray code changes one
    # membership at each step, so the exact integer counts update in place.
    rows = square(full)
    small = sorted(j for j in full if j < MIN_VARIABLE)
    columns = [[a + j for a in small if a + j < HORIZON] for j in odds]
    limits = [search.interval(n) if n >= FIRST_ROW else (0, HORIZON) for n in range(HORIZON)]
    bad = {n for n in range(FIRST_ROW, HORIZON)
           if not limits[n][0] <= rows[n] <= limits[n][1]}
    old = 0
    for k in range(1 << len(odds)):
        mask = k ^ (k >> 1)
        if k:
            diff = mask ^ old
            col = diff.bit_length() - 1
            increment = 2 if mask & diff else -2
            for n in columns[col]:
                rows[n] += increment
                if limits[n][0] <= rows[n] <= limits[n][1]:
                    bad.discard(n)
                else:
                    bad.add(n)
        if not bad:
            return sorted(set(full) | {j for i, j in enumerate(odds) if mask & (1 << i)})
        old = mask
    return None


def smoke():
    ref = SOURCE / REFERENCE
    base = SOURCE / BASE
    receipt = check(ref, base)
    values = coefficients(read_json(ref)["elements"], read_json(base))
    odds = set(read_json(base)["half"])
    fit_args = dict(values=values, domain=odds, seconds=10.0, seed=6604383, workers=1)
    known, status = fit(optional_halves=odds, limit=9, **fit_args)
    if known is None:
        raise ValueError(f"nine-half feasibility fixture returned {status}")
    for n, val in enumerate(square(known)):
        if n >= FIRST_ROW:
            lo, hi = search.interval(n)
            if not 4 * lo <= val <= 4 * hi:
                raise ValueError(f"nine-half solver fixture failed row {n}")
    failed, status = fit(optional_halves=set(), limit=0, **fit_args)
    if failed is not None or status != "INFEASIBLE" or boolean_rounding(values) is not None:
        raise ValueError("four-row rounding obstruction fixture failed")
    print("Verified known nine-half point and exact infeasibility of its Boolean rounding.", receipt, flush=True)


def run():
    import experiment
    plan = read_json(SOURCE / "parity-run.json")
    stop = time.monotonic() + plan["seconds"]
    trial = 0
    ref = SOURCE / REFERENCE
    reference = read_json(ref)["elements"]
    mix = read_json(SOURCE / "relaxations/horizon-4383-rational-mixture.json")
    donors = [(set(reference) - set(m["remove"])) | set(m["add"]) for m in mix["members"]]
    while time.monotonic() < stop:
        if trial % 10 == 0:
            experiment.refresh()
            if experiment.horizon(experiment.best_global()) >= HORIZON:
                break
            path = best_point(experiment.checkout / experiment.area)
            values = coefficients(reference, read_json(path))
        count = sum(v == 1 for v in values.values())
        seed = plan["seed"] + trial
        rng = random.Random(seed)
        domain, optional = sample_domain(values, donors, trial, rng)
        seconds = min(rng.choice(plan["trial_seconds"]), max(0.05, stop - time.monotonic()))
        candidate, status = fit(values, domain, optional, count - 1, seconds, seed, plan["workers"])
        if trial % 10 == 0 or candidate is not None:
            print(f"trial={trial} seed={seed} domain={len(domain)} target<={count - 1} status={status}", flush=True)
        if candidate is not None:
            payload = specification(ref, candidate, seed, trial)
            if len(payload["half"]) >= count:
                raise ValueError("optimizer returned an invalid parity budget")
            check_path = experiment.work / "parity-candidate.json"
            write_json(check_path, payload)
            check(ref, check_path, original_core=False)
            rounded = boolean_rounding(candidate)
            if rounded is not None:
                output = experiment.work / "parity-boolean.json"
                search.record(output, HORIZON, rounded, dyadic=False)
                experiment.push_record(experiment.checked(output))
                break
            publish_fraction(payload)
            values = candidate
        trial += 1


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("smoke", "run"))
    args = parser.parse_args()
    if args.mode == "smoke":
        smoke()
    else:
        run()
