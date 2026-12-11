#!/usr/bin/env python3
"""Source-bound replay of the unchanged E107 residual bank, session 3823.

This verifies finite research components. It does not claim canonical H2 acceptance.
Original W9061580/W9061629, b95b, 92ea and a639 attributions are preserved.
"""
from __future__ import annotations

import argparse
import datetime as dt
import hashlib
import json
import os
from pathlib import Path
import re
import signal
import subprocess
import time

WORK = Path('/workspace/scratch/be1be249ffd4')
REPO = WORK / 'mw-e107'
OUT = REPO / 'verification/e107-reduced-9538/session-3823/residual'
BASE = WORK / 'runtime/e107-3823/base'
TOOLCHAIN = WORK / 'runtime/elan/toolchains/leanprover--lean4---v4.33.1'
PIN = '2c5ca191a5326ece13f334c262bce79f8d816863'
EXPECTED_VERSION = 'Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)'
BATCH_PATH = 'verification/e107-reduced-9538/session-a639/support/batches/batches.json'
PREFIX = 'verification/e107-reduced-9538/session-b95b/numeric/'
SPLIT = PREFIX + 'canonical-chunks-proposal/separate/'
BASE_MODULES = ['ChunkCore'] + [f'Block{i}' for i in range(49)] + ['Symbolic', 'Bridge', 'BoundCore', 'CopyCore', 'E107MaskCutA639']
PATHS = {m: SPLIT + m + '.lean' for m in BASE_MODULES[:-3]}
PATHS.update({'BoundCore': PREFIX + 'bound-case10/BoundCore.lean',
              'CopyCore': PREFIX + 'copy-batch/CopyCore.lean',
              'E107MaskCutA639': 'lemmas/E107MaskCutA639.lean'})
ALLOWED_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}


def now():
    return dt.datetime.now(dt.timezone.utc).isoformat()


def sha(data):
    return hashlib.sha256(data).hexdigest()


def write_json(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    temp = path.with_suffix(path.suffix + '.tmp')
    temp.write_text(json.dumps(value, indent=2) + '\n')
    temp.replace(path)


def git_bytes(path):
    return subprocess.check_output(['git', 'show', f'{PIN}:{path}'], cwd=REPO)


def fingerprint(path):
    data = path.read_bytes()
    return {'path': str(path), 'bytes': len(data), 'sha256': sha(data)}


def environment():
    env = os.environ.copy()
    env['PATH'] = str(TOOLCHAIN / 'bin') + os.pathsep + env.get('PATH', '')
    env['LEAN_PATH'] = str(BASE)
    env['LEAN_SRC_PATH'] = str(BASE)
    env.pop('LEAN_SYSROOT', None)
    env.pop('LEAN_OPTS', None)
    env.pop('ELAN_TOOLCHAIN', None)
    return env


def source(module, expected=None):
    path = PATHS.get(module, f'lemmas/{module}.lean')
    data = git_bytes(path)
    blob = hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()
    tree_blob = subprocess.check_output(['git', 'rev-parse', f'{PIN}:{path}'], cwd=REPO, text=True).strip()
    assert blob == tree_blob, (module, 'Git blob identity mismatch')
    info = {'module': module, 'repository_path': path, 'source_commit': PIN,
            'git_blob': blob, 'sha256': sha(data), 'bytes': len(data),
            'imports': re.findall(r'^import\s+(.+)$', data.decode(), re.M)}
    if expected:
        for key in ['git_blob', 'sha256', 'bytes']:
            assert info[key] == expected[key], (module, key, info[key], expected[key])
        info['indices'] = expected['indices']
        info['references'] = expected['references']
    dest = BASE / f'{module}.lean'
    if dest.exists():
        assert dest.read_bytes() == data, (module, 'staged source differs')
    else:
        dest.write_bytes(data)
    write_json(OUT / 'sources' / f'{module}.json', info)
    return info


def command(module, phase, argv, timeout=1800):
    prefix = OUT / 'logs' / f'{module}.{phase}'
    prefix.parent.mkdir(parents=True, exist_ok=True)
    stdout = prefix.with_suffix(prefix.suffix + '.stdout')
    stderr = prefix.with_suffix(prefix.suffix + '.stderr')
    usage = prefix.with_suffix(prefix.suffix + '.time')
    result = {'phase': phase, 'command': argv, 'resource_observer': 'Python os.wait4',
              'cwd': str(BASE), 'environment': {'PATH_prefix': str(TOOLCHAIN / 'bin'),
                                               'LEAN_PATH': str(BASE), 'LEAN_SRC_PATH': str(BASE)},
              'started_utc': now(), 'timeout_seconds': timeout}
    started = time.monotonic()
    with stdout.open('wb') as out, stderr.open('wb') as err:
        proc = subprocess.Popen(argv, cwd=BASE, env=environment(), stdout=out,
                                stderr=err, start_new_session=True)
        terminated_at = None
        while True:
            ended, status, resources = os.wait4(proc.pid, os.WNOHANG)
            if ended:
                proc.returncode = os.waitstatus_to_exitcode(status)
                result['exit'] = proc.returncode
                break
            if time.monotonic() - started > timeout and terminated_at is None:
                result['timed_out'] = True
                terminated_at = time.monotonic()
                os.killpg(proc.pid, signal.SIGTERM)
            elif terminated_at is not None and time.monotonic() - terminated_at > 5:
                os.killpg(proc.pid, signal.SIGKILL)
            time.sleep(0.05)
        write_json(usage, {'observer': 'os.wait4 direct child resource usage',
                          'user_seconds': resources.ru_utime,
                          'system_seconds': resources.ru_stime,
                          'max_rss_kib': resources.ru_maxrss,
                          'minor_page_faults': resources.ru_minflt,
                          'major_page_faults': resources.ru_majflt})
    result['elapsed_seconds'] = time.monotonic() - started
    result['finished_utc'] = now()
    result['stdout'] = fingerprint(stdout)
    result['stderr'] = fingerprint(stderr)
    result['resources'] = fingerprint(usage) if usage.exists() else None
    result['max_rss_kib'] = resources.ru_maxrss
    result['no_error_diagnostic'] = not re.search(r'(^|\n).*\b(?:error|warning):',
        stdout.read_text(errors='replace') + stderr.read_text(errors='replace'))
    write_json(OUT / 'commands' / f'{module}.{phase}.json', result)
    print(json.dumps({'module': module, 'phase': phase, 'exit': result['exit'],
                      'seconds': round(result['elapsed_seconds'], 3),
                      'max_rss_kib': result.get('max_rss_kib')}), flush=True)
    if result['exit'] != 0 or not result['no_error_diagnostic']:
        raise RuntimeError(f'{module} {phase} did not pass; see {prefix}')
    return result


def axiom_audit(module, names):
    audit_name = 'Audit3823' + module
    text = f'import {module}\n\n' + ''.join(f'#print axioms {name}\n' for name in names)
    audit = BASE / f'{audit_name}.lean'
    audit.write_text(text)
    result = command(module, 'axioms', [str(TOOLCHAIN / 'bin/lean'), '-DwarningAsError=true',
                                     '-R', str(BASE), audit.name])
    stdout = Path(result['stdout']['path']).read_text()
    found = {}
    for name, raw in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", stdout):
        assert name not in found, ('duplicate axiom report', name)
        found[name] = [x.strip() for x in raw.split(',') if x.strip()]
    for name in re.findall(r"'([^']+)' does not depend on any axioms", stdout):
        assert name not in found, ('duplicate axiom report', name)
        found[name] = []
    assert set(found) == set(names), (module, 'named axiom census mismatch', found, names)
    assert all(set(xs) <= ALLOWED_AXIOMS for xs in found.values()), (module, found)
    result['audit_source'] = fingerprint(audit)
    result['named_axioms'] = found
    write_json(OUT / 'commands' / f'{module}.axioms.json', result)
    return result


def verify(module, expected=None, names=None):
    info = source(module, expected)
    receipt_path = OUT / 'modules' / f'{module}.json'
    obj = BASE / f'{module}.olean'
    if receipt_path.exists():
        previous = json.loads(receipt_path.read_text())
        if (previous.get('status') == 'PASS' and previous['source'] == info and obj.exists()
                and previous['object']['sha256'] == sha(obj.read_bytes())):
            for record in previous['commands']:
                for stream in ['stdout', 'stderr']:
                    item = record[stream]
                    assert sha(Path(item['path']).read_bytes()) == item['sha256']
            print(json.dumps({'module': module, 'status': 'REUSED_EXACT_LOCAL_PASS'}), flush=True)
            return previous
        raise RuntimeError(f'{module}: existing receipt/source/object changed; inspect rather than overwrite')
    result = {'module': module, 'scope': 'finite research component; no registered-target acceptance',
              'source': info, 'started_utc': now(), 'status': 'RUNNING', 'commands': []}
    write_json(receipt_path, result)
    result['commands'].append(command(module, 'compile', [str(TOOLCHAIN / 'bin/lean'),
        '-DwarningAsError=true', '-R', str(BASE), '-o', obj.name, f'{module}.lean']))
    result['object'] = fingerprint(obj)
    write_json(receipt_path, result)
    result['commands'].append(command(module, 'kernel', [str(TOOLCHAIN / 'bin/leanchecker'), '-v', module]))
    assert result['object'] == fingerprint(obj), 'object changed during kernel replay'
    if names:
        result['commands'].append(axiom_audit(module, names))
    result['status'] = 'PASS'
    result['finished_utc'] = now()
    write_json(receipt_path, result)
    return result


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('mode', choices=['base', 'probe', 'bank'])
    parser.add_argument('--index', type=int, default=37)
    args = parser.parse_args()
    BASE.mkdir(parents=True, exist_ok=True)
    OUT.mkdir(parents=True, exist_ok=True)
    version = subprocess.check_output([str(TOOLCHAIN / 'bin/lean'), '--version'], text=True).strip()
    assert version == EXPECTED_VERSION, version
    manifest_bytes = git_bytes(BATCH_PATH)
    batches = json.loads(manifest_bytes)['batches']
    (OUT / 'batches.exact.json').write_bytes(manifest_bytes)
    provenance = {'session': 'sess-20261211-2010-3823', 'source_commit': PIN,
                  'compiler_version': version, 'compiler': fingerprint(TOOLCHAIN / 'bin/lean'),
                  'kernel_checker': fingerprint(TOOLCHAIN / 'bin/leanchecker'),
                  'driver': fingerprint(Path(__file__).resolve()),
                  'batch_manifest': fingerprint(OUT / 'batches.exact.json'),
                  'allowed_axioms': sorted(ALLOWED_AXIOMS),
                  'source_mutations': 'Only byte-identical git show staging; original repository files unchanged.'}
    write_json(OUT / 'provenance.json', provenance)
    if args.mode == 'base':
        for module in BASE_MODULES:
            verify(module)
        names = [f'OMA.E107CompactProof.b{i}' for i in range(49)]
        names += ['OMA.E107CompactProof.allBlocks', 'OMA.E107CompactProof.packedRows_eq',
                  'E107Optimized.LazyResolution.valid_of_reader_case', 'E107Copy91.certified',
                  'E107MaskCutA639.combine_holds', 'E107MaskCutA639.start',
                  'E107MaskCutA639.extend', 'E107MaskCutA639.finalize']
        axiom_audit('E107MaskCutA639', names)
        write_json(OUT / 'base-complete.json', {'status': 'PASS', 'finished_utc': now(),
                   'modules': BASE_MODULES, 'base': str(BASE), 'provenance': provenance})
    else:
        assert (OUT / 'base-complete.json').exists(), 'Complete numerical foundation required first'
        selected = [batches[args.index]] if args.mode == 'probe' else batches
        for batch in selected:
            verify(batch['name'], batch, [batch['name'] + '.refuted'])
        if args.mode == 'bank':
            indices = [i for batch in batches for i in batch['indices']]
            assert len(indices) == len(set(indices)) == 808
            write_json(OUT / 'bank-complete.json', {'status': 'PASS', 'finished_utc': now(),
                'modules': [b['name'] for b in batches], 'indices': indices,
                'source_commit': PIN, 'scope': '808 direct semantic refutations only; complement and global target remain separate.'})


if __name__ == '__main__':
    main()
