#!/usr/bin/env python3
"""Bounded exact packed pilot for original row 696. No native-decision proof."""

from pathlib import Path
import datetime as dt
import hashlib
import json
import os
import re
import signal
import subprocess
import time

REPO = Path('/workspace/scratch/423311be99f4/math-work')
RUNTIME = Path('/workspace/scratch/423311be99f4/tools-runtime/h3')
HERE = Path(__file__).resolve().parent
REL = Path('lemmas/E1052SessionA4gm/Row696/Packed.lean')
MODULE = 'lemmas.E1052SessionA4gm.Row696.Packed'
SOURCE = REPO / REL
TIMEOUT = 300
RSS_KIB = 3500 * 1024
VERSION = 'Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)'


def digest(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def group_rss(pgid):
    total = 0
    for path in Path('/proc').glob('[0-9]*'):
        try:
            fields = (path / 'stat').read_text().rpartition(') ')[2].split()
            if int(fields[2]) == pgid:
                for line in (path / 'status').read_text().splitlines():
                    if line.startswith('VmRSS:'):
                        total += int(line.split()[1])
                        break
        except (FileNotFoundError, ProcessLookupError, PermissionError, ValueError, IndexError):
            pass
    return total


env = dict(os.environ, LEAN_PATH=str(RUNTIME), LEAN_NUM_THREADS='1')
receipt = {
    'session_id': 'sess-20261214-0603-a4gm',
    'claim_commit': 'd1df1c88b5df39b1ef771448a775e10c177f76c4',
    'source_commit': '61fa3e91347285df3e135ed9ecc204f34b9a0f56',
    'packet_index': 696, 'row_id': 'ordinary-594-18593',
    'scope': 'One original exact Boolean test via the newly checked packed bridge',
    'official_stock_checked': False, 'registered_H3_proved': False,
    'started_utc': dt.datetime.now(dt.timezone.utc).isoformat(),
    'status': 'in_progress', 'commands': [], 'inputs': [],
    'environment': {key: env[key] for key in ('LEAN_PATH', 'LEAN_NUM_THREADS', 'ELAN_TOOLCHAIN')},
    'limits': {'lean_heap_mib': 2800, 'rss_limit_mib': 3500,
               'timeout_seconds': TIMEOUT, 'rss_poll_seconds': 0.05},
    'candidate_path': str(REL), 'candidate_sha256': digest(SOURCE),
}


def save():
    (HERE / 'receipt.json').write_text(json.dumps(receipt, indent=2) + '\n')


def run(label, argv, cwd=REPO):
    out = HERE / (label + '.stdout')
    err = HERE / (label + '.stderr')
    rec = {'label': label, 'argv': list(map(str, argv)), 'cwd': str(cwd),
           'started_utc': dt.datetime.now(dt.timezone.utc).isoformat(),
           'timeout_seconds': TIMEOUT, 'rss_limit_kib': RSS_KIB,
           'peak_sampled_rss_kib': 0, 'timed_out': False, 'memory_limit_hit': False}
    receipt['commands'].append(rec)
    save()
    begin = time.monotonic()
    with out.open('wb') as stdout, err.open('wb') as stderr:
        p = subprocess.Popen(rec['argv'], cwd=cwd, env=env, stdout=stdout,
                             stderr=stderr, start_new_session=True)
        while p.poll() is None:
            rss = group_rss(p.pid)
            rec['peak_sampled_rss_kib'] = max(rec['peak_sampled_rss_kib'], rss)
            if rss > RSS_KIB or time.monotonic() - begin > TIMEOUT:
                rec['memory_limit_hit'] = rss > RSS_KIB
                rec['timed_out'] = time.monotonic() - begin > TIMEOUT
                os.killpg(p.pid, signal.SIGTERM)
                try:
                    p.wait(timeout=5)
                except subprocess.TimeoutExpired:
                    os.killpg(p.pid, signal.SIGKILL)
                    p.wait()
                break
            time.sleep(0.05)
        p.wait()
    rec.update(exit_code=p.returncode, wall_seconds=time.monotonic() - begin,
               stdout_path=out.name, stderr_path=err.name,
               stdout_sha256=digest(out), stderr_sha256=digest(err))
    save()
    print(json.dumps({k: rec[k] for k in ('label', 'exit_code', 'wall_seconds',
                      'peak_sampled_rss_kib', 'timed_out', 'memory_limit_hit')}), flush=True)
    if p.returncode != 0 or rec['timed_out'] or rec['memory_limit_hit']:
        raise RuntimeError('Command failed: ' + label)
    return out.read_text(), err.read_text()


try:
    version, stderr = run('lean-version', ['lean', '--version'])
    assert version.strip() == VERSION and not stderr
    receipt['lean_version'] = version.strip()
    for mod in ['PureNumericDefault', 'PackedWorklist',
                'lemmas.E1052SessionA4gm.Expand',
                'lemmas.H3ResidualF2f3.Composition',
                'lemmas.H3SegmentedF2f3.Adapter',
                'lemmas.E1052SessionA4gm.PackedAdvance',
                'lemmas.E1052SessionA4gm.ScanBridge']:
        rel = Path(mod.replace('.', '/'))
        obj = RUNTIME / rel.with_suffix('.olean')
        src = RUNTIME / rel.with_suffix('.lean')
        if not src.exists():
            src = REPO / rel.with_suffix('.lean')
        receipt['inputs'].append({'module': mod, 'source_path': str(src),
             'source_sha256': digest(src), 'object_path': str(obj),
             'object_sha256': digest(obj)})
    assert receipt['inputs'][0]['source_sha256'] == 'a79cd8ce002cbd6c952e536a0fa31ebb0be92ad586ae40a4ac2811f1bc4e3e1c'
    assert receipt['inputs'][0]['object_sha256'] == '17d6165e17493bfb30a5eff642ed152c886213d6f3b9c8b9f805c6779833f9b9'
    assert digest(HERE / 'Packed.lean') == receipt['candidate_sha256']
    target = RUNTIME / REL.with_suffix('.olean')
    target.parent.mkdir(parents=True, exist_ok=True)
    out, err = run('compile-packed', ['lean', '-j1', '-DElab.async=false',
        '-DwarningAsError=true', '-M2800', '-o', target, REL])
    if out or err:
        raise RuntimeError('Strict proof compile had nonempty output')
    receipt['object_sha256'] = digest(target)
    audit = 'import ' + MODULE + '\n\n' + ''.join(
        '#print axioms E1052SessionA4gm.Row696.' + name + '\n'
        for name in ('position', 'packedAccepted', 'accepted', 'closed'))
    audit_path = HERE / 'AxiomAudit.lean'
    audit_path.write_text(audit)
    out, err = run('axiom-audit', ['lean', '-j1', '-DElab.async=false',
        '-DwarningAsError=true', '-M2800', audit_path])
    pattern = re.compile(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)")
    if err or pattern.sub('', out).strip():
        raise RuntimeError('Unexpected axiom audit output')
    axioms = {m.group(1): ([] if not m.group(2) else [x.strip() for x in m.group(2).split(',')])
              for m in pattern.finditer(out)}
    assert list(axioms) == ['E1052SessionA4gm.Row696.' + name
                           for name in ('position', 'packedAccepted', 'accepted', 'closed')]
    assert all(set(a).issubset({'propext', 'Classical.choice', 'Quot.sound'}) for a in axioms.values())
    receipt['axioms'] = axioms
    out, err = run('fresh-kernel', ['leanchecker', '--fresh', '--verbose', MODULE], RUNTIME)
    assert not err and out == 'replaying ' + MODULE + ' with --fresh\n'
    for inp in receipt['inputs']:
        assert digest(inp['source_path']) == inp['source_sha256']
        assert digest(inp['object_path']) == inp['object_sha256']
    assert digest(SOURCE) == receipt['candidate_sha256']
    assert digest(target) == receipt['object_sha256']
    receipt.update(status='accepted_exact_original_row', exit_code=0,
                   exact_original_test_proved=True, fresh_kernel_closure=True)
except Exception as error:
    receipt.update(status='failed', exit_code=1, error=str(error))
finally:
    receipt['finished_utc'] = dt.datetime.now(dt.timezone.utc).isoformat()
    save()
print(json.dumps({'status': receipt['status'], 'error': receipt.get('error')}), flush=True)
raise SystemExit(receipt['exit_code'])
