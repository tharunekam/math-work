"""Advance independent finite prefixes and push exact, strictly improved records."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time


search = Path(__file__).resolve().parent
checkout = Path('checkpoints').resolve()
area = Path(os.environ['SEARCH'])
branch = os.environ['BRANCH']
work = Path(os.environ['RUNNER_TEMP'])
plan = json.loads((search / 'experiment.json').read_text())


def git(*args):
    subprocess.run(['git', '-C', str(checkout), *args], check=True)


def refresh():
    git('fetch', '--quiet', 'origin', branch)
    git('reset', '--hard', 'FETCH_HEAD')


def horizon(path):
    return int(path.stem.split('-')[-1])


def global_records():
    return [path for dirname in ['intermediate', 'certificates']
            for path in (checkout / area / dirname).glob('horizon-*.json')]


def best_global():
    return max(global_records(), key=horizon)


def family_seed(family):
    rows = list((checkout / area / 'families' / family).glob('horizon-*.json'))
    seed = search / 'bank' / plan['families'][family]['file']
    return max(rows, key=horizon) if rows else seed


def checked(path):
    for script, switches in [('search.py', ['--verify']), ('packed_check.py', [])]:
        subprocess.run([sys.executable, str(search / script), *switches, str(path)], check=True)
    return json.loads(path.read_text())


def push_record(payload, family=None, *, save_global=True, save_family=False):
    h = payload['horizon']
    for attempt in range(4):
        refresh()
        paths = []
        if save_global and h > horizon(best_global()):
            folder = 'certificates' if h & (h-1) == 0 else 'intermediate'
            paths.append(area / folder / f'horizon-{h}.json')
        if save_family and family is not None:
            saved = json.loads(family_seed(family).read_text())
            frozen = plan['families'][family]['freeze']
            if [v for v in saved['elements'] if v < frozen] != [v for v in payload['elements'] if v < frozen]:
                raise ValueError('protected family prefix changed')
            if saved['horizon'] < h:
                paths.append(area / 'families' / family / f'horizon-{h}.json')
        if not paths:
            return
        blob = json.dumps(payload, separators=(',', ':')) + '\n'
        for relative in paths:
            dest = checkout / relative
            dest.parent.mkdir(exist_ok=True, parents=True)
            dest.write_text(blob)
        checked(checkout / paths[0])
        git('add', '--', *map(str, paths))
        label = family or 'global search'
        git('commit', '-m', f'Erdos66: check {label} through row {h-1}; root 1 sorry')
        try:
            git('push', 'origin', f'HEAD:refs/heads/{branch}')
            print(f'Published {paths} sha256 {hashlib.sha256(blob.encode()).hexdigest()}', flush=True)
            return
        except subprocess.CalledProcessError:
            if attempt == 3:
                raise
            time.sleep(2**attempt)


def publish_improvements(out, family, force=False):
    if not out.exists():
        return
    data = json.loads(out.read_text())
    h = data['horizon']
    old = horizon(best_global())
    power = 1 << old.bit_length()
    while power < h:
        truncation = {**data, 'horizon': power, 'elements': [v for v in data['elements'] if v < power]}
        push_record(truncation)
        power *= 2
    save_global = h > old and (h == power or force or h - old >= 384)
    save_family = False
    if family is not None:
        before = json.loads(family_seed(family).read_text())['horizon']
        save_family = h > before and (force or h - before >= 384)
    if save_global or save_family:
        push_record(data, family, save_global=save_global, save_family=save_family)


def run():
    stop = time.monotonic() + plan['wall_seconds']
    for index, trial in enumerate(plan['trials']):
        refresh()
        if horizon(best_global()) >= plan['max_horizon'] or time.monotonic() >= stop:
            break
        family = trial.get('family')
        seed = family_seed(family) if family else best_global()
        checked(seed)
        out = work / f'frontier-{index}.json'
        argv = [sys.executable, '-u', str(search / 'frontier.py'), '--resume', str(seed),
                '--output', str(out), '--seed', str(plan['seed'] + index),
                '--seconds', str(min(trial['seconds'], max(0.01, stop-time.monotonic()))),
                '--attempt-seconds', str(trial['attempt_seconds']), '--max-horizon', str(plan['max_horizon'])]
        freeze = plan['families'][family]['freeze'] if family else trial.get('freeze')
        if freeze is not None:
            argv.extend(['--freeze-prefix', str(freeze)])
        print(' '.join(argv), flush=True)
        with subprocess.Popen(argv, stdout=subprocess.PIPE, text=True) as proc:
            for line in proc.stdout:
                print(line, end='', flush=True)
                if re.match(r'Verified every row ', line):
                    publish_improvements(out, family)
            if proc.wait():
                raise RuntimeError(f'frontier solver exited {proc.returncode}')
        publish_improvements(out, family, force=True)
    refresh()
    print(f'Largest certified exclusive horizon: {horizon(best_global())}', flush=True)


if __name__ == '__main__':
    if plan.get('mode') == 'boolean-faces':
        settings = plan['boolean_faces']
        runner = search / 'hosted_boolean_faces.py'
        subprocess.run([sys.executable, '-u', str(runner), '--seconds', str(settings['seconds']),
                        '--target', str(settings['target']), '--seed', str(settings['seed']),
                        '--jobs', str(settings['jobs'])], check=True)
    elif plan.get('mode') == 'lp-refit':
        refit = plan['lp_refit']
        runner = search / 'hosted_lp_refits.py'
        if hashlib.sha256(runner.read_bytes()).hexdigest() != refit['solver_sha256']:
            raise ValueError('LP refit source differs from the experiment configuration')
        subprocess.run([sys.executable, '-u', str(runner),
                        '--budget', str(refit['seconds']), '--target', str(refit['target']),
                        '--seed', str(refit['seed']), '--jobs', str(refit['jobs']),
                        '--lp-seconds', str(refit['lp_seconds']), '--walk-seconds', str(refit['walk_seconds']),
                        '--refresh-seconds', str(refit['refresh_seconds'])], check=True)
    else:
        run()
