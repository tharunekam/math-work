#!/usr/bin/env python3
"""Strictly replay the four Core six-slot ranges, with byte-bound safe cache reuse."""

from pathlib import Path
import argparse
import base64
import datetime
import hashlib
import json
import os
import re
import shutil
import subprocess
import time


def digest(data):
    return hashlib.sha256(data).hexdigest()


def now():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--timeout', type=int, default=1200)
    parser.add_argument('--pause-file', type=Path,
                        default=Path(__file__).resolve().parent / 'core.pause')
    parser.add_argument('--resume', action='store_true', help='clear the module-boundary pause flag')
    args = parser.parse_args()
    root = Path(__file__).resolve().parent
    original = root / 'packet/sources'
    repaired = root / 'repaired'
    stage = root / 'validated-core'
    stage.mkdir(exist_ok=True)
    bindir = root.parent / 'runtime/lean-4.33.1-linux/bin'
    lean, checker = (str(bindir / n) for n in ('lean', 'leanchecker'))
    plan_path = root / 'packet/module-plan.json'
    repair_path = root / 'source-repair.json'
    plan = json.loads(plan_path.read_text())
    repairs = json.loads(repair_path.read_text())
    changed = {x['module']: x for x in repairs['changed_modules']}
    receipt_path = root / 'core-replay-receipt.json'
    receipt = (json.loads(receipt_path.read_text()) if receipt_path.exists() else
               dict(started_utc=now(), commands=[], modules={}, verdict='incomplete'))
    if args.resume:
        args.pause_file.unlink(missing_ok=True)
    if receipt.get('inputs'):
        receipt.setdefault('input_history', []).append(receipt['inputs'])
    receipt['verdict'] = 'incomplete'
    receipt['attempt_started_utc'] = now()
    receipt['inputs'] = dict(
        original_packet_sha256=repairs['source_packet_sha256'],
        module_plan_sha256=digest(plan_path.read_bytes()),
        source_repair_sha256=digest(repair_path.read_bytes()),
        generator_sha256=digest((root / 'repair_sources_audited.py').read_bytes()),
        replay_script_sha256=digest(Path(__file__).read_bytes()),
        lean_binary_sha256=digest(Path(lean).read_bytes()),
        leanchecker_binary_sha256=digest(Path(checker).read_bytes()))
    archive = root / 'original.tar.gz.b64'
    if archive.exists():
        assert digest(base64.b64decode(archive.read_bytes())) == repairs['source_packet_sha256']
    env = dict(os.environ, LEAN_PATH='.', LEAN_NUM_THREADS='1',
               PATH=str(bindir) + os.pathsep + os.environ.get('PATH', ''))

    def save():
        receipt_path.write_text(json.dumps(receipt, indent=2) + '\n')

    def run(command, tag):
        start = time.monotonic()
        receipt['running'] = dict(tag=tag, command=command, started_utc=now())
        save()
        print('START', tag, flush=True)
        try:
            process = subprocess.run(command, cwd=stage, env=env, capture_output=True,
                                     text=True, timeout=args.timeout)
            code, stdout, stderr = process.returncode, process.stdout, process.stderr
        except subprocess.TimeoutExpired as err:
            code = 124
            stdout = err.stdout.decode() if isinstance(err.stdout, bytes) else err.stdout or ''
            stderr = err.stderr.decode() if isinstance(err.stderr, bytes) else err.stderr or ''
        item = dict(tag=tag, command=command, cwd=str(stage),
                    started_utc=receipt['running']['started_utc'],
                    seconds=round(time.monotonic() - start, 3), exit_code=code,
                    stdout=stdout, stderr=stderr)
        receipt['commands'].append(item)
        receipt.pop('running', None)
        save()
        print('DONE', tag, code, item['seconds'], flush=True)
        if code:
            receipt['verdict'] = 'failed'
            receipt['failed_command'] = item
            save()
            raise RuntimeError(json.dumps(item))
        return item

    version = run([lean, '--version'], 'lean-version')['stdout']
    assert '4.33.1' in version and '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in version
    receipt['lean_version'] = version.strip()
    private_count = 0
    for name, expected in plan.items():
        assert digest((original / (name + '.lean')).read_bytes()) == expected, name
    for name, record in changed.items():
        old = (original / (name + '.lean')).read_text()
        new = (repaired / (name + '.lean')).read_text()
        assert digest(old.encode()) == record['original_sha256']
        assert digest(new.encode()) == record['derived_sha256']
        match = re.search(r'^theorem (\w+) : ([^\n]+) :=\n', old, re.M)
        assert match and match.groups() == (record['theorem'], record['type']), name
        prefix = old[:match.start()]
        assert new.startswith(prefix), name
        suffix = new[len(prefix):]
        if suffix.startswith('set_option maxRecDepth 40000 in\n'):
            suffix = suffix[len('set_option maxRecDepth 40000 in\n'):]
        assert suffix.startswith(f'theorem {record["theorem"]} : {record["type"]} := by\n')
        assert 'theorem ' not in old[match.end():]
        declarations = r'^((?:private )?(?:theorem|def|lemma|abbrev|opaque)\s+\w+)'
        assert re.findall(declarations, old, re.M) == re.findall(declarations, new, re.M)
        private_count += len(re.findall(r'^private theorem ', prefix, re.M))
    receipt['source_audit'] = dict(original_modules=len(plan), repaired_modules=len(changed),
                                    unchanged_private_theorems=private_count,
                                    all_public_names_and_type_text_preserved=True)

    order, seen = [], set()
    def visit(name):
        if name in seen:
            return
        seen.add(name)
        assert name in plan, name
        text = (original / (name + '.lean')).read_text()
        for dep in re.findall(r'^import (\S+)\s*$', text, re.M):
            if dep not in ('Init', 'Std'):
                visit(dep)
        order.append(name)
    cases = [(7, 3), (31, 5), (41, 6), (53, 6)]
    for N, k in cases:
        visit(f'ResidualSixCase{N}x4d7f')
    receipt['module_order'] = order

    old_cache_path = root / 'aggregation-receipt.json'
    old_cache = json.loads(old_cache_path.read_text())
    old_stage = root / 'aggregation'
    old_cache_sha = digest(old_cache_path.read_bytes())
    for index, name in enumerate(order, 1):
        if args.pause_file.exists():
            receipt['verdict'] = 'paused'
            receipt['paused_utc'] = now()
            receipt['next_module'] = name
            save()
            print('PAUSED before', name, flush=True)
            return
        source = (repaired if name in changed else original) / (name + '.lean')
        data = source.read_bytes()
        sha = digest(data)
        destination = stage / (name + '.lean')
        destination.write_bytes(data)
        obj = stage / (name + '.olean')
        previous = receipt['modules'].get(name)
        if previous:
            assert previous['source_sha256'] == sha and obj.exists(), name
            assert previous['olean_sha256'] == digest(obj.read_bytes()), name
            print('RESUME', index, name, flush=True)
            continue
        cached = old_cache.get('modules', {}).get(name)
        if cached and cached['source_sha256'] == sha:
            assert digest((old_stage / (name + '.lean')).read_bytes()) == sha
            assert digest((old_stage / (name + '.olean')).read_bytes()) == cached['olean_sha256']
            commands = old_cache['commands']
            assert any(c['argv'][-1] == name + '.lean' and c['exit_code'] == 0 for c in commands)
            assert any(c['argv'] == ['leanchecker', name] and c['exit_code'] == 0 for c in commands)
            shutil.copyfile(old_stage / (name + '.olean'), obj)
            receipt['modules'][name] = dict(
                source_sha256=sha, olean_sha256=cached['olean_sha256'],
                mode='reused strict compile and kernel replay',
                prior_receipt=str(old_cache_path), prior_receipt_sha256=old_cache_sha)
            save()
            print('REUSE', index, name, flush=True)
            continue
        print('MODULE', index, '/', len(order), name, flush=True)
        run([lean, '-j1', '-DElab.async=false', '-DwarningAsError=true',
             '-o', name + '.olean', name + '.lean'], 'compile:' + name)
        run([checker, name], 'kernel:' + name)
        receipt['modules'][name] = dict(source_sha256=sha, olean_sha256=digest(obj.read_bytes()),
                                         mode='fresh strict compile and kernel replay')
        save()

    lines = [f'import ResidualSixCase{N}x4d7f' for N, k in cases]
    lines += ['', 'namespace SixReplayAudit']
    for N, k in cases:
        expected = '[(6, [3, 5, 13])]' if N == 7 else '[]'
        lines += [f'theorem range_{N} : ResidualEffectiveBound.sixRange4d7f {N} {k} = {expected} :=',
                  f'  ResidualEffectiveBound.six_range_{N}',
                  f'#print axioms ResidualEffectiveBound.six_range_{N}']
    lines += ['end SixReplayAudit', '']
    audit = stage / 'SixReplayAudit.lean'
    audit.write_text('\n'.join(lines))
    audited = run([lean, '-j1', '-DElab.async=false', '-DwarningAsError=true',
                   '-o', 'SixReplayAudit.olean', 'SixReplayAudit.lean'], 'compile:SixReplayAudit')
    for N, k in cases:
        assert f"'ResidualEffectiveBound.six_range_{N}' depends on axioms: [propext]" in audited['stdout']
    run([checker, 'SixReplayAudit'], 'kernel:SixReplayAudit')
    receipt['final_audit'] = dict(source_sha256=digest(audit.read_bytes()),
                                 olean_sha256=digest((stage / 'SixReplayAudit.olean').read_bytes()),
                                 theorem_names=[f'ResidualEffectiveBound.six_range_{N}' for N, k in cases],
                                 allowed_axioms=['propext'], stdout=audited['stdout'])
    receipt['verdict'] = 'passed'
    receipt['completed_utc'] = now()
    receipt.pop('failed_command', None)
    save()
    print('PASSED', len(order), 'modules plus final exact-type/axiom/kernel audit', flush=True)


if __name__ == '__main__':
    main()
