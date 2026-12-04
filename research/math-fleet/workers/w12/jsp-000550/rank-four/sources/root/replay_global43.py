#!/usr/bin/env python3
"""Root replay of the frozen 4/3 Selmer prerequisites; no rank inference from BNF."""
import argparse
import datetime
import hashlib
import json
import os
from pathlib import Path
import subprocess
import time

LANE = Path(__file__).resolve().parents[1]
OUT = LANE / 'root' / 'global43-replay'
GP_ROOT = Path('/workspace/scratch/f1d5558bde9c/cube-research/elliptic/runtime/usr')
GP = GP_ROOT / 'bin/gp'
ENV = dict(os.environ, LD_LIBRARY_PATH=str(GP_ROOT / 'lib/x86_64-linux-gnu'))

def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def verify_manifest(path, base):
    got = {}
    for line in path.read_text().splitlines():
        h, name = line.split(maxsplit=1)
        f = base / name
        assert sha(f) == h, str(f)
        got[name] = h
    return got

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('mode', choices=['minkowski', 'global'])
    args = parser.parse_args()
    OUT.mkdir(parents=True, exist_ok=True)
    source = LANE / 'general/rank43'
    if args.mode == 'minkowski':
        script = source / 'minkowski9.gp'
        body = 'pol18=y^18+23*y^16+143*y^14-279*y^12-4420*y^10-1524*y^8+56048*y^6+105968*y^4+47296*y^2+2880;\n' + script.read_text()
        target = OUT / 'minkowski-input.gp'
        target.write_text(body)
        inputs = {str(script.relative_to(LANE)):sha(script), str(target.relative_to(LANE)):sha(target)}
        command = [str(GP), '-fq', '-s', '512M', str(target)]
    else:
        base = LANE / 'search2/rank-review/global-certification'
        inputs = verify_manifest(base / 'GLOBAL_REVIEW_SHA256SUMS', base)
        command = ['python3', str(base / 'review.py'), '--gp', str(GP)]
    start = datetime.datetime.now(datetime.timezone.utc).isoformat()
    tick = time.monotonic()
    run = subprocess.run(command, env=ENV, text=True, capture_output=True, timeout=300)
    (OUT / (args.mode + '.stdout')).write_text(run.stdout)
    (OUT / (args.mode + '.stderr')).write_text(run.stderr)
    assert run.returncode == 0, (run.returncode, run.stderr)
    assert not run.stderr, run.stderr
    if args.mode == 'minkowski':
        assert run.stdout.splitlines()[-1] == 'MINKOWSKI CERTIFIED 190000 principal ideals 17140'
        result = {'all_principal_ideal_HNF_equalities':17140, 'minkowski_bound':190000}
    else:
        result = json.loads(run.stdout)
        assert result == json.loads((base / 'review.json').read_text())
        assert verify_manifest(base / 'GLOBAL_REVIEW_SHA256SUMS', base) == inputs
    receipt = {'mode':args.mode, 'started_at':start, 'finished_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),
               'seconds':time.monotonic()-tick, 'command':command, 'returncode':run.returncode,
               'gp_sha256':sha(GP), 'source_sha256':inputs,
               'stdout_sha256':sha(OUT / (args.mode + '.stdout')), 'stderr_empty':True, 'result':result}
    (OUT / (args.mode + '.receipt.json')).write_text(json.dumps(receipt, indent=2)+'\n')
    print(json.dumps({'mode':args.mode,'seconds':receipt['seconds'],'verified':True,
                      'receipt':str(OUT / (args.mode + '.receipt.json'))}))

if __name__ == '__main__':
    main()
