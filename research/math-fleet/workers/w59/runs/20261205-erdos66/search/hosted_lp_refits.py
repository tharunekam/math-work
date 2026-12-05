"""Refit closed finite prefixes using parity-tight linear relaxations and seeded integer repairs."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
from pathlib import Path
import random
import subprocess
import tempfile
import time
import warnings

import numpy as np
from scipy.optimize import linprog, OptimizeWarning
from scipy.sparse import coo_array, vstack

import packed_check
import search
from verify_fractional_boundary import bounds


def digest(blob):
    return hashlib.sha256(blob).hexdigest()


def payload_bytes(horizon, points):
    return (json.dumps(search.certificate(horizon, points), separators=(',', ':')) + '\n').encode()


def rounded_guesses(points, cut, target, seed, lp_seconds, profile='continuation'):
    """Reproduce both historical rounding schedules, with all integer row bounds exact."""
    rows = bounds(points, cut, target)
    width = target - cut
    row_indices, columns, lower, upper = [], [], [], []
    for n, (lo, hi, entries) in rows.items():
        lower.append(lo)
        upper.append(hi)
        for column in entries:
            row_indices.append(n-cut)
            columns.append(column-cut)
    matrix = coo_array((np.ones(len(columns)), (row_indices, columns)),
                       shape=(width, width)).tocsr()
    selected = set(points)
    bits = np.array([int(x in selected) for x in range(cut, target)])
    rng = np.random.default_rng(seed)
    if profile == 'bootstrap':
        cost_range, rounding_range = (.05, 2.), (.12, .88)
    elif profile == 'continuation':
        cost_range, rounding_range = (.15, 1.85), (.15, .85)
    else:
        raise ValueError(f'unknown rounding profile {profile}')
    objective = (1-2*bits)*rng.uniform(*cost_range, width)
    with warnings.catch_warnings():
        warnings.filterwarnings('ignore', message='Unrecognized options detected:.*threads',
                                category=OptimizeWarning)
        lp = linprog(objective, A_ub=vstack([-matrix, matrix]), b_ub=np.r_[-np.array(lower), upper],
                     bounds=(0, 1), method='highs', options={'threads': 1, 'time_limit': lp_seconds})
    if not lp.success:
        return
    frozen = [x for x in points if x < cut]
    for randomized in (False, True):
        threshold = rng.uniform(*rounding_range, width) if randomized else .5
        guess = frozen + [cut+int(j) for j in np.flatnonzero(lp.x >= threshold)]
        # The bootstrap used a separately recorded walk seed. Its rounding RNG
        # was untouched before the second guess; later runs drew both walk seeds here.
        walk_seed = int(rng.integers(1, 2**30)) if profile == 'continuation' else None
        yield randomized, guess, walk_seed


def attempt(binary, parent, cut, target, seed, args, deadline):
    h, points = parent
    lp_seconds = min(args.lp_seconds, deadline - time.monotonic())
    if lp_seconds <= 0:
        return None
    for randomized, guess, walk_seed in rounded_guesses(points, cut, target, seed, lp_seconds):
        seconds = min(args.walk_seconds, int(deadline - time.monotonic()))
        if seconds < 1:
            return None
        fields = [cut, target, seconds, walk_seed, len(guess), *guess]
        try:
            proc = subprocess.run([str(binary)], input=' '.join(map(str, fields)), text=True,
                                  capture_output=True, timeout=seconds + 2)
        except subprocess.TimeoutExpired:
            continue
        if proc.returncode == 1:
            continue
        proc.check_returncode()
        result = list(map(int, proc.stdout.split()))
        search.verify(search.certificate(target, result), dyadic=False)
        if [x for x in result if x < cut] != [x for x in points if x < cut]:
            raise ValueError('integer repair changed the frozen prefix')
        selected = set(result)
        horizon = target
        while horizon < args.target:
            lo, hi = search.interval(horizon)
            count = sum(horizon-a in selected for a in result)
            if not lo <= count <= hi:
                break
            horizon += 1
        search.verify(search.certificate(horizon, result), dyadic=False)
        original = set(points)
        step = dict(source_sha256=digest(payload_bytes(h, points)), cut=cut, lp_seed=seed,
                    stochastic_rounding=randomized, walk_seed=walk_seed,
                    guess_remove=sorted(original-set(guess)), guess_add=sorted(set(guess)-original),
                    result_sha256=digest(payload_bytes(horizon, result)), walk_target=target,
                    result_horizon=horizon)
        return (horizon, result), step
    return None


def refresh(experiment, bank):
    experiment.refresh()
    paths = sorted(experiment.global_records(), key=experiment.horizon, reverse=True)[:10]
    for path in paths:
        h, points = search.read(path, dyadic=False)
        if experiment.horizon(path) != h:
            raise ValueError(f'filename and data disagree: {path}')
        bank[digest(payload_bytes(h, points))] = (h, points)
    return experiment.horizon(paths[0])


def run(args):
    import experiment  # The existing publisher reads the hosted checkout environment here.

    rng = random.Random(args.seed)
    deadline = time.monotonic() + args.budget
    source = Path(search.__file__).with_name('weighted_frontier.cc')
    bank = {}
    with tempfile.TemporaryDirectory(dir=experiment.work, prefix='lp-refit-') as folder:
        scratch = Path(folder)
        binary = scratch / 'weighted'
        subprocess.run(['g++', '-std=c++17', '-O3', '-Wall', '-Wextra', '-Werror',
                        str(source), '-o', str(binary)], check=True)
        best = refresh(experiment, bank)
        next_refresh = time.monotonic() + args.refresh_seconds
        print(f'Starting from H{best}, {len(bank)} refreshed donors, target {args.target}.', flush=True)
        with ThreadPoolExecutor(args.jobs) as pool:
            while best < args.target and time.monotonic() + 1 < deadline:
                if time.monotonic() >= next_refresh:
                    best = refresh(experiment, bank)
                    next_refresh = time.monotonic() + args.refresh_seconds
                    if best >= args.target:
                        break
                donors = sorted(bank.values(), key=lambda p: -p[0])[:10]
                jobs = []
                for _ in range(args.jobs):
                    parent = donors[0] if rng.random() < .82 else rng.choice(donors[:8])
                    h = parent[0]
                    target = min(args.target, max(best+1, h+rng.choice((1,1,2,3,4,6,8,12,16))))
                    # The first successful path refit 9% to 36% of each donor.
                    distance = rng.choice((.09,.10,.12,.13,.14,.16,.19,.22,.26,.30,.36))
                    cut = max(64, (target+1)//2, round(h*(1-distance)))
                    if cut > h or cut >= target:
                        continue
                    jobs.append(pool.submit(attempt, binary, parent, cut, target,
                                            rng.randrange(1, 2**30), args, deadline))
                for future in jobs:
                    outcome = future.result()
                    if outcome is None:
                        continue
                    witness, step = outcome
                    horizon, points = witness
                    if horizon <= best:
                        continue
                    output = scratch / f'horizon-{horizon}.json'
                    output.write_bytes(payload_bytes(horizon, points))
                    packed_check.verify(output)
                    print('REPLAY ' + json.dumps(step, separators=(',', ':')), flush=True)
                    # Every in-memory donor is either durable or has a complete replay step.
                    bank[step['result_sha256']] = witness
                    experiment.publish_improvements(output, None, force=True)
                    best = experiment.horizon(experiment.best_global())
                if len(bank) > 32:
                    keep = sorted(bank.items(), key=lambda e: -e[1][0])[:24]
                    bank = dict(keep)
    experiment.refresh()
    print(f'Largest verified horizon {experiment.horizon(experiment.best_global())}.', flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--budget', required=True, type=int)
    parser.add_argument('--target', required=True, type=int)
    parser.add_argument('--seed', type=int, default=177198445)
    parser.add_argument('--jobs', type=int, default=2)
    parser.add_argument('--lp-seconds', type=int, default=4)
    parser.add_argument('--walk-seconds', type=int, default=5)
    parser.add_argument('--refresh-seconds', type=int, default=90)
    args = parser.parse_args()
    if args.target < 65 or min(args.budget, args.jobs, args.lp_seconds, args.walk_seconds,
                               args.refresh_seconds) < 1:
        parser.error('a target of at least 65 and positive search parameters are required')
    run(args)
