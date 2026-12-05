"""Refit finite prefixes subject to parity-correct, single-row lookahead constraints."""
import argparse
from bisect import bisect_right
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
import hashlib
import json
from pathlib import Path
import random
import subprocess
import tempfile
import time

import packed_check
import search


@dataclass(frozen=True)
class Prefix:
    horizon: int
    points: tuple
    lookahead: int


def future_failure(horizon, points, length):
    """Return the first infeasible separate future row, or None."""
    if not 0 <= length <= horizon:
        raise ValueError('single-row formula requires lookahead between zero and the horizon')
    selected = set(points)
    for n in range(horizon, horizon + length):
        base = sum(n - a in selected for a in points)
        capacity = base + 2 * bisect_right(points, n - horizon)
        low, high = search.interval(n)
        smallest = max(base, low)
        smallest += (smallest - base) % 2
        if smallest > min(high, capacity):
            return n, base, capacity, low, high
    return None


def compile_solver(binary):
    source = Path(__file__).with_name('lookahead_frontier.cc')
    subprocess.run(['g++', '-std=c++17', '-O3', '-Wall', '-Wextra', '-Werror',
                    str(source), '-o', str(binary)], check=True)


def trial(binary, points, cut, horizon, lookahead, seed, seconds):
    start = [p for p in points if p < horizon]
    data = ' '.join(map(str, [cut, horizon, lookahead, seconds, seed, len(start), *start]))
    try:
        result = subprocess.run([str(binary)], input=data, text=True, capture_output=True,
                                timeout=seconds + 2)
    except subprocess.TimeoutExpired:
        return None
    if result.returncode == 1:
        return None
    if result.returncode:
        raise RuntimeError(f'solver exit {result.returncode}: {result.stderr.strip()}')
    found = list(map(int, result.stdout.split()))
    search.verify(search.certificate(horizon, found), dyadic=False)
    if [p for p in found if p < cut] != [p for p in start if p < cut]:
        raise ValueError('solver changed frozen membership')
    bad = future_failure(horizon, found, lookahead)
    if bad:
        raise ValueError(f'solver accepted an individually infeasible future row: {bad}')
    return Prefix(horizon, tuple(found), lookahead)


def register(pool, prefix):
    key = (prefix.horizon, prefix.points)
    before = pool.get(key)
    if before is None or before.lookahead < prefix.lookahead:
        pool[key] = prefix


def refreshed_starts(experiment, pool):
    """Discover certificates again from the refreshed checkpoint checkout."""
    experiment.refresh()
    paths = sorted(experiment.global_records(), key=experiment.horizon, reverse=True)[:8]
    highest = experiment.horizon(paths[0])
    family_folder = experiment.checkout / experiment.area / 'families'
    for family in sorted(family_folder.glob('*')):
        records = list(family.glob('horizon-*.json'))
        if records:
            top = max(records, key=experiment.horizon)
            if experiment.horizon(top) >= highest - 512:
                paths.append(top)
    for path in paths:
        h, points = search.read(path, dyadic=False)
        if h != experiment.horizon(path):
            raise ValueError(f'filename disagrees with certificate: {path}')
        register(pool, Prefix(h, tuple(points), 0))
        for length in (16, 48, 96, 160):
            cut = h - length
            if cut < 64 or length >= cut:
                continue
            # The donor already witnesses every row of this lookahead interval.
            register(pool, Prefix(cut, tuple(p for p in points if p < cut), length))
    return highest


def smoke(binary, seed_path, scratch):
    # The certified donor provides a real extension through the lookahead rows.
    h, donor = search.read(seed_path, dyadic=False)
    target, length, cut = 256, 24, 176
    if h < target + length:
        raise ValueError('smoke test needs a certified donor through row 279')
    good = [x for x in donor if x < target]
    search.verify(search.certificate(target, good))
    if future_failure(target, good, length):
        raise ValueError('known donor failed lookahead')
    for removed in good:
        if removed < cut:
            continue
        damaged = [x for x in good if x != removed]
        try:
            search.verify(search.certificate(target, damaged))
        except ValueError:
            break
    else:
        raise ValueError('seed has no deletion exposing a tight certified row')
    # A certified closed prefix can still fail in its immediate future.
    # This fixture deletes 107 from the archived H=512 donor below 128.
    # Its actual rows survive; row 130 then needs at least eight pairs
    # but the largest attainable count is six.
    closed = [x for x in donor if x < 128 and x != 107]
    search.verify(search.certificate(128, closed))
    failure = future_failure(128, closed, 24)
    if failure != (130, 2, 6, 8, 20):
        raise ValueError(f'unexpected single-row regression result: {failure}')
    candidate = trial(binary, damaged, cut, target, length, 6604377, 5)
    if candidate is None:
        raise RuntimeError('failed to repair smoke witness')
    output = scratch / 'smoke.json'
    search.record(output, target, list(candidate.points))
    packed_check.verify(output)
    print(f'Smoke rejected row 130 for the closed H=128 prefix, repaired a deletion of {removed}, '
          'and checked rows 64..255 and single-row feasibility through 279.')


def choose(pool, rng):
    ranks = sorted(pool.values(), key=lambda p: p.horizon + .45 * p.lookahead, reverse=True)
    # Keep diversity among recent certificates and independently repaired branches.
    parents = ranks[:rng.choice([4, 12, 24, 48])]
    return rng.choice(parents)


def hosted(args):
    import experiment  # The published workflow supplies its checkout environment.

    rng = random.Random(args.seed)
    stop = time.monotonic() + args.budget
    with tempfile.TemporaryDirectory(dir=experiment.work, prefix='w59-lookahead-') as local:
        scratch = Path(local)
        binary = scratch / 'lookahead-frontier'
        compile_solver(binary)
        pool = {}
        highest = refreshed_starts(experiment, pool)
        next_refresh = time.monotonic() + args.refresh_seconds
        print(f'Starting from {highest}; {len(pool)} distinct seeds; target {args.target}.',
              flush=True)
        with ThreadPoolExecutor(args.jobs) as executor:
            while highest < args.target:
                now = time.monotonic()
                if now >= stop:
                    break
                if now >= next_refresh:
                    highest = refreshed_starts(experiment, pool)
                    next_refresh = time.monotonic() + args.refresh_seconds
                    if highest >= args.target:
                        break
                seconds = min(args.trial_seconds, int(stop - time.monotonic()))
                if seconds < 1:
                    break
                jobs = []
                for _ in range(args.jobs):
                    parent = choose(pool, rng)
                    horizon = min(args.target, parent.horizon + rng.choice((2, 4, 8, 12, 16, 24, 32)))
                    length = min(rng.choice((8, 16, 32, 48, 64, 96)), horizon - 2)
                    cut = max(64, (horizon + length + 1) // 2,
                              parent.horizon - rng.choice((120, 200, 320, 460, 680, 960, 1400)))
                    if cut >= horizon:
                        continue
                    seed = rng.randrange(1, 2**30)
                    job = executor.submit(trial, binary, parent.points, cut, horizon,
                                          length, seed, seconds)
                    jobs.append((job, parent, cut, seed))
                for job, parent, cut, seed in jobs:
                    result = job.result()
                    if result is None:
                        continue
                    register(pool, result)
                    if result.horizon > highest:
                        payload = search.certificate(result.horizon, list(result.points))
                        output = scratch / f'horizon-{result.horizon}.json'
                        output.write_text(json.dumps(payload, separators=(',', ':')) + '\n')
                        packed_check.verify(output)
                        digest = hashlib.sha256(output.read_bytes()).hexdigest()
                        print(f'Candidate H={result.horizon}, lookahead={result.lookahead}, '
                              f'parent={parent.horizon}, cut={cut}, seed={seed}, '
                              f'sha256={digest}', flush=True)
                        # Existing publisher refreshes at each push, compares the current
                        # global record, and independently verifies before staging its file.
                        experiment.publish_improvements(output, None, force=True)
                        highest = experiment.horizon(experiment.best_global())
                if len(pool) > 128:
                    keep = sorted(pool.values(),
                                  key=lambda p: p.horizon + .45 * p.lookahead, reverse=True)[:96]
                    pool = {(p.horizon, p.points): p for p in keep}
    experiment.refresh()
    print(f'Largest certified horizon {experiment.horizon(experiment.best_global())}.', flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_subparsers(dest='mode', required=True)
    check = modes.add_parser('smoke')
    check.add_argument('seed_file', type=Path)
    run = modes.add_parser('run')
    run.add_argument('--budget', type=int, required=True, help='total search wall seconds')
    run.add_argument('--target', type=int, required=True, help='exclusive candidate horizon')
    run.add_argument('--seed', type=int, default=6604377)
    run.add_argument('--jobs', type=int, default=2)
    run.add_argument('--trial-seconds', type=int, default=5)
    run.add_argument('--refresh-seconds', type=int, default=120)
    args = parser.parse_args()
    if args.mode == 'smoke':
        with tempfile.TemporaryDirectory() as local:
            scratch = Path(local)
            binary = scratch / 'lookahead-frontier'
            compile_solver(binary)
            smoke(binary, args.seed_file, scratch)
        return
    if min(args.budget, args.jobs, args.trial_seconds, args.refresh_seconds) <= 0 or args.target < 65:
        parser.error('positive budgets, workers, and refresh intervals and a target >=65 required')
    hosted(args)


if __name__ == '__main__':
    main()
