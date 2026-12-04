#!/usr/bin/env python3
"""Replay frozen independent ratio-two certificates without a global-rank claim."""
import argparse
import datetime
import hashlib
import json
import os
from pathlib import Path
import subprocess
import time

LANE = Path(__file__).resolve().parents[1]
OUT = LANE / 'root/ratio2-replay'
GP_ROOT = Path('/workspace/scratch/f1d5558bde9c/cube-research/elliptic/runtime/usr')
GP = GP_ROOT / 'bin/gp'
ENV = dict(os.environ, LD_LIBRARY_PATH=str(GP_ROOT / 'lib/x86_64-linux-gnu'))

def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def manifest(base, name='REVIEW_SHA256SUMS', member_base=None):
    path = base / name
    member_base = base if member_base is None else member_base
    found = {str(path.relative_to(LANE)): sha(path)}
    for line in path.read_text().splitlines():
        digest, rel = line.split(maxsplit=1)
        p = (member_base / rel).resolve()
        assert p.is_relative_to(LANE.resolve())
        assert sha(p) == digest, str(p)
        found[str(p.relative_to(LANE))] = digest
    return found

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('mode', choices=['field', 'local', 'controls', 'orbits', '701', 'degree10', 'brauer', 'brauer-review', 'steinberg'])
    mode = ap.parse_args().mode
    manifest_name = 'REVIEW_SHA256SUMS'
    member_base = None
    if mode == 'steinberg':
        base = LANE / 'search2/ratio2-steinberg-review'
        script, target = 'verify.py', 'verify.json'
    elif mode == 'brauer-review':
        base = LANE / 'search2/ratio2-brauer-review'
        script, target = 'review.py', 'review.json'
    elif mode == 'brauer':
        base = LANE / 'c/ratio2-brauer'
        script, target = 'verify.py', 'proof.json'
        manifest_name = 'MANIFEST.sha256'
        member_base = LANE
    elif mode == 'degree10':
        base = LANE / 'search2/ratio2-degree10'
        script, target = 'verify.py', 'degree10.json'
        manifest_name = 'DEGREE_TEN_SHA256SUMS'
    elif mode == 'orbits':
        base = LANE / 'search2/ratio2-rank-review'
        script, target = 'orbits.py', 'orbits.json'
    elif mode == '701':
        base = LANE / 'search2/ratio2-701-review'
        script, target = 'verify.py', 'verify.json'
    else:
        base = LANE / 'search2/ratio2-review'
        script, target = mode + '.py', mode + '.json'
    before = manifest(base, manifest_name, member_base)
    cmd = ['python3', str(base / script)]
    if mode not in ('orbits', 'brauer'):
        cmd += ['--gp', str(GP)]
    OUT.mkdir(parents=True, exist_ok=True)
    start = datetime.datetime.now(datetime.timezone.utc).isoformat()
    tick = time.monotonic()
    run = subprocess.run(cmd, cwd=base, env=ENV, capture_output=True, timeout=300)
    stdout = OUT / (mode + '.stdout')
    stderr = OUT / (mode + '.stderr')
    stdout.write_bytes(run.stdout)
    stderr.write_bytes(run.stderr)
    assert run.returncode == 0, (run.returncode, run.stderr.decode())
    assert not run.stderr, run.stderr.decode()
    assert run.stdout == (base / target).read_bytes(), mode + ' differs from frozen receipt'
    assert manifest(base, manifest_name, member_base) == before
    rec = dict(mode=mode, started_at=start,
        finished_at=datetime.datetime.now(datetime.timezone.utc).isoformat(),
        seconds=time.monotonic()-tick, command=cmd, returncode=run.returncode,
        stderr_empty=True, byte_identical_to=str((base / target).relative_to(LANE)),
        source_sha256=before, gp_sha256=sha(GP),
        stdout_sha256=sha(stdout), stderr_sha256=sha(stderr),
        scope='Finite descent, exact controls, correspondence identity, or known-subgroup exhaustion as specified; no full global rank or original-problem claim')
    receipt = OUT / (mode + '.receipt.json')
    receipt.write_text(json.dumps(rec, indent=2) + '\n')
    print(json.dumps(dict(mode=mode, verified=True, seconds=rec['seconds'], receipt=str(receipt))))

if __name__ == '__main__':
    main()
