"""Exhaust all normalized rank-16 rows strictly below 13/20, with durable shards."""
import argparse
from fractions import Fraction
from hashlib import sha256
import json
import math
import os
from pathlib import Path
import subprocess
import time

from depth15_hosted import PROBLEM, RECEIPTS, fingerprint, head, push_file, read_at
from depth15_search import b3, cost

PLAN = PROBLEM / 'Depth16StrictRequest.json'
FILES = ('depth16_strict.py', 'depth15_search.py', 'depth15_hosted.py', 'depth15_seed.cpp')
BASE = Fraction(13, 20)
FLAGS = ('-std=c++17', '-O3', '-Wall', '-Wextra')


def configuration():
    plan = json.loads(PLAN.read_text())
    assert plan['rank'] == 16 and Fraction(plan['initial_strict_threshold']) == BASE
    assert plan['sources'] == {name: fingerprint(PROBLEM / name) for name in FILES}
    return plan


def seeds(plan):
    pool = [(0,)]
    for rank in range(2, 6):
        cap = (BASE.numerator*rank**3-1)//BASE.denominator
        pool = [r+(x,) for r in pool for x in range(r[-1]+1, cap+1) if b3(r+(x,))]
    stride = plan['stride']
    assert len(pool) == plan['total'] and math.gcd(stride, len(pool)) == 1
    pool = [pool[i*stride % len(pool)] for i in range(len(pool))]
    assert sha256(b''.join(map(bytes, pool))).hexdigest() == plan['pool_sha256']
    cuts = [i*len(pool)//len(plan['ranges']) for i in range(len(plan['ranges'])+1)]
    assert plan['ranges'] == [list(x) for x in zip(cuts, cuts[1:])]
    return pool


def compile_checker(plan, stage):
    source = (PROBLEM / 'depth15_seed.cpp').read_text()
    assert sha256(source.encode()).hexdigest() == plan['base_cpp_sha256']
    original, replacement = 'constexpr int length = 15;', 'constexpr int length = 16;'
    assert source.count(original) == 1
    generated = source.replace(original, replacement)
    assert sha256(generated.encode()).hexdigest() == plan['generated_cpp_sha256']
    cpp, exe = stage / 'depth16.cpp', stage / 'depth16'
    cpp.write_text(generated)
    subprocess.run(['c++', *FLAGS, str(cpp), '-o', str(exe)], check=True)
    return exe


def witness_bound(row):
    if row is None:
        return BASE
    assert len(row) == 16 and row[0] == 0 and row == sorted(set(row)) and b3(row)
    bound = cost(row)
    assert bound < BASE
    return bound


def shard_file(i):
    return RECEIPTS / f'depth16-strict-13-20-shard-{i}.json'


def validated(state, plan, span):
    a, b = span
    assert state['epoch'] == plan['epoch'] and state['range'] == span
    assert state['pool_sha256'] == plan['pool_sha256']
    assert state['source_sha256'] == plan['sources']
    assert a <= state['next_seed'] <= b
    assert state['visited'] >= state['next_seed']-a
    assert state['complete'] == (state['next_seed'] == b)
    assert Fraction(state['bound']) == witness_bound(state['row'])
    return state


def search(i, minutes):
    plan = configuration()
    pool = seeds(plan)
    span = plan['ranges'][i]
    a, b = span
    path = shard_file(i)
    old = read_at(head(), path)
    if old:
        state = validated(old, plan, span)
        if state['complete']:
            print(f'shard {i} already exhausted')
            return
    else:
        state = {'epoch': plan['epoch'], 'pool_sha256': plan['pool_sha256'],
                 'source_sha256': plan['sources'], 'range': span, 'next_seed': a,
                 'visited': 0, 'bound': str(BASE), 'row': None, 'complete': False,
                 'active_seconds': 0}
    stage = Path(os.environ['RUNNER_TEMP'])
    exe = compile_checker(plan, stage)
    state.update(binary_sha256=fingerprint(exe), compile_flags=list(FLAGS),
                 compiler=subprocess.check_output(['c++', '--version'], text=True).splitlines()[0],
                 workflow='https://github.com/'+os.environ['GITHUB_REPOSITORY']+
                          '/actions/runs/'+os.environ['GITHUB_RUN_ID'])
    started = last_saved = time.monotonic()
    previous = state['active_seconds']
    bound = witness_bound(state['row'])
    for index in range(state['next_seed'], b):
        seed = pool[index]
        result = subprocess.run([str(exe), str(bound.numerator), str(bound.denominator),
                                 *map(str, seed)], check=True, text=True, capture_output=True)
        lines = result.stdout.splitlines()
        if len(lines) not in (1, 2):
            raise ValueError('unexpected search output')
        nodes = int(lines[0])
        assert nodes > 0
        improved = len(lines) == 2
        if improved:
            row = list(map(int, lines[1].split()))
            new = witness_bound(row)
            assert tuple(row[:5]) == seed and new < bound
            bound = new
            state.update(row=row, bound=str(bound))
        now = time.monotonic()
        state.update(next_seed=index+1, complete=index+1 == b, visited=state['visited']+nodes,
                     active_seconds=round(previous+now-started, 3))
        out_of_time = now-started >= 60*minutes
        if improved or state['complete'] or out_of_time or now-last_saved >= 480:
            validated(state, plan, span)
            push_file(path, state, f"Erdos41: exhaust rank-16 shard {i} through seed {index+1} (root 1 sorry)")
            print(f"shard={i} next={index+1} bound={bound} nodes={state['visited']}", flush=True)
            last_saved = now
        if out_of_time:
            return


def aggregate():
    plan = configuration()
    seeds(plan)
    rev = head()
    states = []
    for i, span in enumerate(plan['ranges']):
        value = read_at(rev, shard_file(i))
        if value is not None:
            validated(value, plan, span)
        if value is None or not value['complete']:
            print(f'shard {i} incomplete; restart this workflow to resume')
            return
        states.append(value)
    best = min(states, key=lambda st: Fraction(st['bound']))
    result = {'epoch': plan['epoch'], 'snapshot_commit': rev, 'pool_sha256': plan['pool_sha256'],
              'source_sha256': plan['sources'], 'total_five_prefixes': plan['total'],
              'visited': sum(st['visited'] for st in states), 'bound': best['bound'],
              'conclusion': 'exact optimum' if best['row'] else 'global lower bound',
              'row': best['row'], 'generated_cpp_sha256': plan['generated_cpp_sha256'],
              'ranges': [st['range'] for st in states],
              'shard_files': [str(shard_file(i)) for i in range(len(states))],
              'workflow': 'https://github.com/'+os.environ['GITHUB_REPOSITORY']+
                          '/actions/runs/'+os.environ['GITHUB_RUN_ID']}
    push_file(RECEIPTS / 'depth16-strict-13-20-result.json', result,
              f"Erdos41: establish rank-16 {result['conclusion']} {result['bound']} (root 1 sorry)")
    print(json.dumps(result, indent=2))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--shard', type=int, choices=range(4))
    parser.add_argument('--minutes', type=int, default=75)
    args = parser.parse_args()
    if args.shard is None:
        aggregate()
    else:
        search(args.shard, args.minutes)
