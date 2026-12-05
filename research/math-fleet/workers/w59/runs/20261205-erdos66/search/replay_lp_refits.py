"""Reproduce checked finite advances from exact rounded guesses without an LP solver."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile

import packed_check
import search
from weighted_frontier import trial


def digest(data):
    return hashlib.sha256(data).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source', type=Path)
    parser.add_argument('receipt', type=Path)
    parser.add_argument('--seconds', type=int, default=60, help='maximum time for each seeded walk')
    parser.add_argument('--verify-lp', action='store_true', help='also reconstruct each rounded guess via SciPy')
    args = parser.parse_args()
    if args.seconds < 1:
        parser.error('positive per-walk budget required')
    plan = json.loads(args.receipt.read_bytes())
    solver = Path(search.__file__).with_name('weighted_frontier.cc')
    if digest(solver.read_bytes()) != plan['solver_sha256']:
        raise ValueError('unexpected weighted solver source')
    with tempfile.TemporaryDirectory() as folder:
        scratch = Path(folder)
        binary = scratch / 'weighted'
        subprocess.run(['g++', '-std=c++17', '-O3', '-Wall', '-Wextra', '-Werror',
                        str(solver), '-o', str(binary)], check=True)
        original = search.read(args.source, dyadic=False)
        h, points = original
        normalized = (json.dumps(search.certificate(h, points), separators=(',', ':')) + '\n').encode()
        witnesses = {digest(args.source.read_bytes()): original, digest(normalized): original}
        for step in plan['steps']:
            horizon, points = witnesses[step['source_sha256']]
            target = step['walk_target']
            if not horizon < step['result_horizon'] or not step['cut'] < target <= step['result_horizon']:
                raise ValueError('invalid horizon transition')
            guess = set(points)
            additions, removals = set(step['guess_add']), set(step['guess_remove'])
            if not removals <= guess or additions & guess:
                raise ValueError('guess differs from its recorded donor')
            guess.difference_update(removals)
            guess.update(additions)
            if args.verify_lp:
                from hosted_lp_refits import rounded_guesses
                candidates = rounded_guesses(points, step['cut'], target, step['lp_seed'],
                                             args.seconds, step.get('profile', 'continuation'))
                target_mode = step['stochastic_rounding']
                if not any(set(g) == guess and (seed is None or seed == step['walk_seed'])
                           for mode, g, seed in candidates if mode == target_mode):
                    raise ValueError('the LP did not reproduce the recorded rounded guess')
            result = trial(binary, sorted(guess), step['cut'], target, step['walk_seed'], args.seconds)
            if result is None:
                raise RuntimeError(f'walk exceeded its budget at H={target}')
            payload = search.certificate(step['result_horizon'], result)
            checked = search.verify(payload, dyadic=False)
            blob = (json.dumps(payload, separators=(',', ':')) + '\n').encode()
            if digest(blob) != step['result_sha256']:
                raise ValueError('different checked output')
            dest = scratch / f"horizon-{step['result_horizon']}.json"
            dest.write_bytes(blob)
            packed_check.verify(dest)
            witnesses[step['result_sha256']] = checked
            print(f"Reproduced {step['result_sha256']}", flush=True)


if __name__ == '__main__':
    main()
