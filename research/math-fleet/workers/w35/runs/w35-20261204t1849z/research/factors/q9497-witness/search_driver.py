#!/usr/bin/env python3
"""Deterministic, disjoint q9497 ECM lanes with immediate factor verification."""
import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
from datetime import datetime, timezone
import hashlib
import json
import re
import subprocess
import time

from resume_ecm import ROOT, ECM, STOP, save_receipt


def run_lane(part, start, count, b1, b2):
    input_path = ROOT / f'aur-q9497-{part}.txt'
    raw = input_path.read_bytes()
    N = int(raw)
    expected = 2**9497 - 2**4749 + 1 if part == 'L' else (2**9497 + 2**4749 + 1) // 5
    assert N == expected and pow(2, 18994, N) == N - 1
    input_hash = hashlib.sha256(raw).hexdigest()
    executable_hash = hashlib.sha256(ECM.read_bytes()).hexdigest()
    completed = []
    for sigma in range(start, start + count):
        if STOP.is_set():
            break
        prefix = ROOT / f'q9497-{part}-ecm-sigma{sigma}-B{b1}-B2{b2}'
        assert not any(prefix.with_suffix(s).exists() for s in ('.json', '.stdout.log', '.stderr.log', '.residue'))
        command = [str(ECM), '-sigma', str(sigma), '-maxmem', '128', '-save',
                   str(prefix.with_suffix('.residue')), str(b1), str(b2)]
        timeout = False
        begun = time.monotonic()
        with input_path.open('rb') as src, prefix.with_suffix('.stdout.log').open('wb') as out, prefix.with_suffix('.stderr.log').open('wb') as err:
            try:
                rc = subprocess.run(command, stdin=src, stdout=out, stderr=err, timeout=600).returncode
            except subprocess.TimeoutExpired:
                rc, timeout = None, True
        row = {'q': 9497, 'part': part, 'method': 'ECM', 'sigma': sigma, 'command': command,
               'input_sha256': input_hash, 'ecm_sha256': executable_hash,
               'exit_code': rc, 'timeout': timeout, 'elapsed_seconds': round(time.monotonic()-begun, 3),
               'at_utc': datetime.now(timezone.utc).isoformat(), 'factors': []}
        for value in re.findall(r'Factor found in step\s+\d+\s*:\s*(\d+)', prefix.with_suffix('.stdout.log').read_text(), re.I):
            d = int(value)
            assert d > 1 and N % d == 0 and pow(2, 18994, d) == d - 1
            item = {'r': d, 'proper': d < N, 'digits': len(value), 'mod3': d % 3, 'mod5': d % 5,
                    'verified_divides_input': True, 'verified_pow_mod_eq_neg_one': True,
                    'direct_criterion_witness': d % 3 == 2 and d % 5 != 0}
            row['factors'].append(item)
            if d < N:
                STOP.set()
                print(json.dumps({'event': 'verified_factor', **row, 'factor': item}), flush=True)
        save_receipt(prefix.with_suffix('.json'), row)
        completed.append(row)
        if row['factors'] or timeout or rc != 0 or len(completed) % 4 == 0 or len(completed) == count:
            print(json.dumps({'event': 'lane_progress', 'part': part, 'first_sigma': start,
                              'last_sigma': sigma, 'completed': len(completed), 'exit_code': rc,
                              'timeout': timeout, 'factors': row['factors']}), flush=True)
        if rc != 0 and not row['factors']:
            STOP.set()
    return {'part': part, 'first_sigma': start, 'runs': len(completed),
            'seconds': round(sum(row['elapsed_seconds'] for row in completed), 3), 'stopped': STOP.is_set()}


if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('--first-seed', type=int, default=9510001)
    ap.add_argument('--lanes', type=int, default=2)
    ap.add_argument('--per-lane', type=int, default=16)
    ap.add_argument('--b1', type=int, default=500000)
    ap.add_argument('--b2', type=int, default=50000000)
    ap.add_argument('--workers', type=int, default=4)
    args = ap.parse_args()
    assert 1 <= args.per_lane <= 1000 and 1 <= args.lanes <= 10
    with ThreadPoolExecutor(args.workers) as pool:
        jobs = [pool.submit(run_lane, part, args.first_seed + 10000*lane + (1000 if part == 'M' else 0),
                            args.per_lane, args.b1, args.b2)
                for lane in range(args.lanes) for part in ('L', 'M')]
        for job in as_completed(jobs):
            print(json.dumps({'event': 'lane_done', **job.result()}), flush=True)
