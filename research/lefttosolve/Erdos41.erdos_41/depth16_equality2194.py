"""Exhaust the remote part of the 2194/3375 equality face, per fixed second and third rank."""
from fractions import Fraction
from hashlib import sha256
from itertools import combinations_with_replacement
import json
import os
from pathlib import Path
import subprocess
import sys
import time

from depth15_hosted import PROBLEM, RECEIPTS, head, read_at, push_file

SOURCE_HASH = '4c1fb1a66b882dd463db97d31b9ef6f62febbb9959d105bfd268b4ea0de8d967'
PRICE = Fraction(2194, 3375)


def main(second, half):
    if second not in range(1, 5) or half not in (0, 1):
        raise ValueError('unsupported shard')
    source = PROBLEM / 'depth16_anchor_prefix.cpp'
    if sha256(source.read_bytes()).hexdigest() != SOURCE_HASH:
        raise ValueError('wrong anchored solver')
    binary = Path(os.environ['RUNNER_TEMP']) / 'w48_anchor2194'
    build = ['c++', '-std=c++20', '-O3', '-DNDEBUG', str(source), '-o', str(binary)]
    subprocess.run(build, check=True)
    binary_hash = sha256(binary.read_bytes()).hexdigest()
    compiler = subprocess.check_output(['c++', '--version'], text=True).splitlines()[0]
    thirds = list(range(second + 1, 18))
    midpoint = (len(thirds) + 1) // 2
    thirds = thirds[:midpoint] if half == 0 else thirds[midpoint:]
    for third in reversed(thirds):
        path = RECEIPTS / f'depth16-anchor2194-r15-a2-{second}-a3-{third}.json'
        revision = head()
        existing = read_at(revision, path)
        if existing:
            if (existing['source_sha256'] != SOURCE_HASH or existing['third'] != third
                    or existing['second'] != second or existing['exit_status'] != 0):
                raise ValueError('incompatible fixed-rank receipt')
            if existing['result']['solutions']:
                print('existing equality witness', existing['result']['first_witness'])
                return
            continue
        args = ['16','2194','3375','15','2194',str(second),'1',str(third)]
        command = [str(binary), *args]
        start = time.monotonic()
        completed = subprocess.run(command, text=True, capture_output=True, check=True)
        result = json.loads(completed.stdout)
        nodes = result['nodes']
        if (len(nodes) != 17 or nodes[2] != 1 or result['n'] != 16
                or result['anchor_rank'] != 15 or result['anchor'] != 2194
                or result['second'] != second or result['p'] != 2194
                or result['q'] != 3375 or result['stop_on_solution'] != 1
                or result['solutions'] not in (0,1)):
            raise ValueError('malformed native output')
        if result['solutions']:
            row = result['first_witness']
            if (len(row) != 16 or row[:3] != [0,second,third] or row[14] != 2194
                    or any(a >= b for a,b in zip(row,row[1:]))
                    or max(Fraction(a,i**3) for i,a in enumerate(row,1)) != PRICE
                    or len({sum(t) for t in combinations_with_replacement(row,3)}) != 816):
                raise ValueError('witness validation failed')
        elif result['first_witness'] is not None or nodes[-1]:
            raise ValueError('inconsistent empty result')
        elapsed = round(time.monotonic()-start,3)
        receipt = dict(source_sha256=SOURCE_HASH, binary_sha256=binary_hash,
                       source_commit=os.environ['GITHUB_SHA'], compiler=compiler, build=build,
                       command=command, exit_status=0, stderr=completed.stderr,
                       seconds=elapsed, second=second, third=third, result=result,
                       workflow='https://github.com/'+os.environ['GITHUB_REPOSITORY']+
                                '/actions/runs/'+os.environ['GITHUB_RUN_ID'])
        push_file(path, receipt, f'Erdos41 w48: exhaust rank-16 equality prefix 0,{second},{third} at 2194/3375')
        print(second,third,sum(nodes),result['first_witness'],flush=True)
        if result['solutions']:
            return


if __name__ == '__main__':
    main(int(sys.argv[1]), int(sys.argv[2]))
