#!/usr/bin/env python3
"""Strict, source-bound sequential compilation/replay of row696 segments."""
from pathlib import Path
import argparse
import datetime as dt
import hashlib
import json
import os
import signal
import subprocess
import time

REPO = Path('/workspace/scratch/423311be99f4/math-work')
RUNTIME = Path('/workspace/scratch/423311be99f4/tools-runtime/h3')
HERE = Path(__file__).resolve().parent
BIN = Path('/home/agent/.codex/skills/remote-skills/.math-runtime-sess-20261214-0603-a4gm/elan/toolchains/leanprover--lean4---v4.33.1/bin')
VERSION = 'Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)'

def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()

def rss(pgid):
    total = 0
    for p in Path('/proc').glob('[0-9]*'):
        try:
            if int((p/'stat').read_text().rpartition(') ')[2].split()[2]) == pgid:
                total += next((int(s.split()[1]) for s in (p/'status').read_text().splitlines()
                               if s.startswith('VmRSS:')), 0)
        except (FileNotFoundError, PermissionError, ProcessLookupError, ValueError, IndexError):
            pass
    return total

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--report', required=True)
parser.add_argument('--kernel', choices=['none', 'normal', 'fresh'], default='normal')
parser.add_argument('sources', nargs='+')
args = parser.parse_args()
assert '/' not in args.report and args.report not in {'.', '..'}
report = HERE / args.report
report.mkdir(exist_ok=False)
env = dict(os.environ, LEAN_PATH=str(RUNTIME), LEAN_NUM_THREADS='1')
receipt = {'session_id': 'sess-20261214-0603-a4gm',
    'claim_commit': 'd1df1c88b5df39b1ef771448a775e10c177f76c4',
    'scope': 'Bounded components for the exact original row696 proof',
    'official_stock_checked': False, 'registered_H3_proved': False,
    'started_utc': dt.datetime.now(dt.timezone.utc).isoformat(),
    'status': 'in_progress', 'runner_sha256': sha(__file__),
    'lean_heap_mib': 1800, 'rss_limit_mib': 2200, 'timeout_seconds': 300,
    'rss_poll_seconds': 0.05, 'commands': [], 'sources': [],
    'environment': {k: env[k] for k in ['LEAN_PATH', 'LEAN_NUM_THREADS', 'ELAN_TOOLCHAIN']}}

def save():
    (report/'receipt.json').write_text(json.dumps(receipt, indent=2)+'\n')

def run(label, cmd, cwd=REPO):
    record = {'label': label, 'argv': [str(a) for a in cmd], 'cwd': str(cwd),
              'started_utc': dt.datetime.now(dt.timezone.utc).isoformat(),
              'peak_sampled_rss_kib': 0, 'timed_out': False, 'memory_limit_hit': False}
    receipt['commands'].append(record)
    save()
    out, err = report/(label+'.stdout'), report/(label+'.stderr')
    start = time.monotonic()
    with out.open('wb') as f, err.open('wb') as g:
        p = subprocess.Popen(record['argv'], cwd=cwd, env=env, stdout=f, stderr=g, start_new_session=True)
        while p.poll() is None:
            current = rss(p.pid)
            record['peak_sampled_rss_kib'] = max(record['peak_sampled_rss_kib'], current)
            if current > 2200*1024 or time.monotonic()-start > 300:
                record['memory_limit_hit'] = current > 2200*1024
                record['timed_out'] = time.monotonic()-start > 300
                os.killpg(p.pid, signal.SIGTERM)
                try: p.wait(timeout=5)
                except subprocess.TimeoutExpired:
                    os.killpg(p.pid, signal.SIGKILL)
                    p.wait()
                break
            time.sleep(0.05)
        p.wait()
    record.update(exit_code=p.returncode, wall_seconds=time.monotonic()-start,
                  stdout_file=out.name, stderr_file=err.name,
                  stdout_sha256=sha(out), stderr_sha256=sha(err))
    save()
    print(json.dumps({k:record[k] for k in ['label','exit_code','wall_seconds',
        'peak_sampled_rss_kib','timed_out','memory_limit_hit']}), flush=True)
    if p.returncode or record['timed_out'] or record['memory_limit_hit']:
        raise RuntimeError('Command failed: '+label)
    return out.read_text(), err.read_text()

try:
    version, stderr = run('lean-version', [BIN/'lean','--version'])
    assert version.strip() == VERSION and not stderr
    receipt['lean_version'] = version.strip()
    for arg in args.sources:
        src = REPO / arg
        rel = src.relative_to(REPO)
        assert str(rel).startswith('lemmas/E1052SessionA4gm/Row696/') and rel.suffix == '.lean'
        module = '.'.join(rel.with_suffix('').parts)
        obj = RUNTIME / rel.with_suffix('.olean')
        obj.parent.mkdir(parents=True, exist_ok=True)
        snapshot = report / src.name
        snapshot.write_bytes(src.read_bytes())
        source = {'path': str(rel), 'sha256': sha(src), 'bytes': src.stat().st_size,
                  'module': module, 'snapshot': snapshot.name}
        receipt['sources'].append(source)
        out, err = run('compile-'+src.stem, [BIN/'lean','-j1','-DElab.async=false',
            '-DwarningAsError=true','-M1800','-o',obj,rel])
        assert not out and not err, 'Strict compile produced nonempty output'
        assert sha(src) == source['sha256']
        source['object_sha256'] = sha(obj)
        if args.kernel != 'none':
            cmd = [BIN/'leanchecker'] + (['--fresh'] if args.kernel=='fresh' else []) + ['--verbose',module]
            out, err = run('kernel-'+src.stem, cmd, RUNTIME)
            assert out == 'replaying '+module+(' with --fresh' if args.kernel=='fresh' else '')+'\n' and not err
            assert sha(obj) == source['object_sha256']
        save()
    receipt.update(status='accepted_scoped_components', exit_code=0)
except Exception as exc:
    receipt.update(status='failed', exit_code=1, error=str(exc))
finally:
    receipt['finished_utc'] = dt.datetime.now(dt.timezone.utc).isoformat()
    save()
print(json.dumps({'status':receipt['status'],'error':receipt.get('error')}),flush=True)
raise SystemExit(receipt['exit_code'])
