#!/usr/bin/env python3
"""Strict native compiler and separate stock leanchecker receipt for the finite lemma."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import time
from datetime import datetime, timezone

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[4]
SOURCE = ROOT / 'lemmas/DyadicShellIdentity7759.lean'
BIN = Path(os.environ.get('DYADIC_LEAN_BIN', str(ROOT.parent / 'lean-runtime/lean-4.33.1-linux/bin')))
EXPECTED_COMMIT = '819816b2e0a3bf405af45ae5c7af2491d8f5bee6'
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
EXPECTED = {
    'sumThrough_zero', 'sumThrough_succ', 'sumThrough_congr', 'sumThrough_mul',
    'weightedPrefix_zero', 'weightedPrefix_succ', 'weightedPrefix_split',
    'cumulative_eq_weightedPrefix', 'shell_eq_cumulative_increments', 'shell_eq_weightedPrefix',
    'cumulative_eq_sum', 'shell_eq_increment_sum', 'shell_eq_difference_sum',
    'shell_identity_of_steps', 'shell_identity', 'endpoint_le_cumulative',
    'shell_le_cumulative', 'cumulative_le_twice_shell', 'two_sided',
    'cumulative_step_le', 'shell_step_le', 'zero_profile', 'shell_eq_zero_iff',
}

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def invoke(label, command, env):
    started = time.monotonic()
    p = subprocess.run(command, cwd=ROOT, env=env, stdout=subprocess.PIPE,
                       stderr=subprocess.PIPE, timeout=180)
    (HERE / (label + '.stdout')).write_bytes(p.stdout)
    (HERE / (label + '.stderr')).write_bytes(p.stderr)
    row = dict(command=command, cwd=str(ROOT), exit_code=p.returncode,
               elapsed_seconds=time.monotonic() - started,
               stdout_file=label + '.stdout', stderr_file=label + '.stderr',
               stdout_sha256=hashlib.sha256(p.stdout).hexdigest(),
               stderr_sha256=hashlib.sha256(p.stderr).hexdigest())
    (HERE / (label + '.command.json')).write_text(json.dumps(row, indent=2) + '\n')
    if p.returncode:
        raise RuntimeError(json.dumps(row) + '\n' + p.stdout.decode() + p.stderr.decode())
    return row, p.stdout, p.stderr

def main():
    source = SOURCE.read_text()
    assert not re.search(r'\b(?:sorry|admit|axiom|unsafe)\b', source)
    assert set(re.findall(r'^theorem ([A-Za-z0-9_]+)', source, re.MULTILINE)) == EXPECTED
    before = digest(SOURCE)
    env = dict(os.environ)
    env['PATH'] = str(BIN) + ':' + env['PATH']
    env['LEAN_PATH'] = str(HERE)
    version = subprocess.check_output([str(BIN / 'lean'), '--version'], env=env, text=True).strip()
    assert '4.33.1' in version and EXPECTED_COMMIT in version
    build, stdout, stderr = invoke('native-compile', [str(BIN / 'lean'), '-j1',
        '-DwarningAsError=true', '-DautoImplicit=false', '-DrelaxedAutoImplicit=false',
        '--json', '-o', str(HERE / 'DyadicShellIdentity7759.olean'),
        str(SOURCE)], env)
    assert not stderr
    audits = {}
    for line in stdout.decode().splitlines():
        row = json.loads(line)
        assert row['severity'] == 'information', row
        match = re.fullmatch(r"'DyadicShellIdentity7759\.([A-Za-z0-9_]+)' "
            r"(?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])", row['data'])
        assert match, row
        name = match[1]
        dependencies = {s.strip() for s in (match[2] or '').split(',') if s.strip()}
        assert name not in audits and dependencies <= ALLOWED
        audits[name] = sorted(dependencies)
    assert set(audits) == EXPECTED
    replay, stdout, stderr = invoke('native-kernel-replay',
        [str(BIN / 'leanchecker'), 'DyadicShellIdentity7759'], env)
    assert not stdout and not stderr
    assert before == digest(SOURCE)
    receipt = dict(session='sess-20261211-2243-7759', observed_utc=datetime.now(timezone.utc).isoformat(),
        scope='Finite List.range dyadic shell identity and comparisons only; not the registered H2 or a Sidon nonexistence theorem.',
        attribution='W96 endpoint-weight criterion; 6b31 dyadic checkpoint; prior session 3727 work retained.',
        git_base_commit=subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip(),
        source_path=str(SOURCE.relative_to(ROOT)), source_sha256=before,
        source_git_blob=subprocess.check_output(['git', 'hash-object', str(SOURCE)], cwd=ROOT, text=True).strip(),
        source_bytes=SOURCE.stat().st_size, object_sha256=digest(HERE / 'DyadicShellIdentity7759.olean'),
        lean_version=version, lean_binary_sha256=digest(BIN / 'lean'),
        leanchecker_binary_sha256=digest(BIN / 'leanchecker'),
        lean_path=env['LEAN_PATH'], strict_compile=build, separate_kernel_replay=replay,
        named_axioms=audits, success=True)
    (HERE / 'receipt.json').write_text(json.dumps(receipt, indent=2) + '\n')
    print(json.dumps(receipt, indent=2))

if __name__ == '__main__':
    main()
