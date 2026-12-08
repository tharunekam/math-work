"""Run the pure Lean import closure and the independent Python/Node graft tests."""
from pathlib import Path
import hashlib
import json
import os
import subprocess
import sys

from check_quartic_closure import main
from depth15_hosted import RECEIPTS
from depth16_global_optimize import push_file

TARGETS = (
    'TwoSiteSevenUniversal', 'SingleCosetExtension', 'TripleResidueCapacity',
    'CrossPairWindowPrice', 'AntipodalTen', 'FifteenCellCliques', 'LongCubicWitnesses',
    'SingerTriangleCancellation', 'SingerGap23', 'SingerGap61', 'CubicMomentPlane',
    'PrimitiveGapExclusion', 'SaturatedGapRigidity', 'UnitTwentyTripleCoverage',
)


def numerical():
    problem = Path(__file__).resolve().parent
    source = ['rounded_graft_certificate.py', 'exact_rounded_graft.js']
    # Retain successful immutable independent numeric receipts; only rerun on source changes.
    hashes = {n: hashlib.sha256((problem / n).read_bytes()).hexdigest() for n in source}
    for old_receipt in sorted(RECEIPTS.glob('rounded-graft-number-check-*.json')):
        old = json.loads(old_receipt.read_text())
        if old.get('all_passed') is True and old.get('sha256') == hashes:
            print(f'Reusing verified numeric receipt {old_receipt.name}')
            return
    cmd = [sys.executable, 'rounded_graft_certificate.py']
    proc = subprocess.run(cmd, cwd=problem, text=True, capture_output=True)
    receipt = {'source_commit': os.environ['GITHUB_SHA'], 'command': cmd,
               'python': sys.version, 'node': subprocess.check_output(['node', '--version'], text=True).strip(),
               'sha256': {n:hashlib.sha256((problem/n).read_bytes()).hexdigest() for n in source},
               'stdout': proc.stdout, 'stderr': proc.stderr, 'exit_status': proc.returncode,
               'independent_checks': []}
    good = proc.returncode == 0
    if good:
        for record in json.loads(proc.stdout):
            call = ['node', 'exact_rounded_graft.js', str(record['h']), str(record['numerator']),
                    str(record['dyadic_denominator']), ','.join(map(str, record['seed']))]
            result = subprocess.run(call, cwd=problem, text=True, capture_output=True)
            check = {'command':call, 'status':result.returncode, 'stdout':result.stdout, 'stderr':result.stderr}
            receipt['independent_checks'].append(check)
            good = good and result.returncode == 0 and json.loads(result.stdout)['safe']
    receipt['all_passed'] = good
    receipt['workflow'] = 'https://github.com/'+os.environ['GITHUB_REPOSITORY']+'/actions/runs/'+os.environ['GITHUB_RUN_ID']
    short = receipt['source_commit'][:12]
    push_file(RECEIPTS/f'rounded-graft-number-check-{short}.json', receipt,
              f'Erdos41: preserve independent Python and Node graft proof checks at {short} [root sorry: 1]')
    if not good:
        raise SystemExit(1)


if __name__ == '__main__':
    if sys.argv[1:] == ['--numbers']:
        numerical()
    elif not sys.argv[1:]:
        main(TARGETS, 'rounded-grafts-hosted', 'rounded graft and cubic window')
    else:
        raise SystemExit('expected no argument or --numbers')
