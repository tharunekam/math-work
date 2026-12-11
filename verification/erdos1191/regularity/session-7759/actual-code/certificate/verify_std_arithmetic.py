#!/usr/bin/env python3
"""Verify only the exact Std proof section; the actual-code assembly is separate."""
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[5]
BUILD = HERE / 'build'
BIN = Path('/workspace/scratch/1ed1e22d0b24/lean-runtime/lean-4.33.1-linux/bin')
SOURCE = ROOT / 'lemmas/EndpointRegularityCertificate7759.lean'
DEPENDENCIES = {
    'DyadicShellIdentity7759': 'f2dfae58cdc9171bd3ae6766e64e5438c44caf5098cfe68f3ebe394d685499a3',
    'FiniteSquareTelescoping7759': '95823316366e007a80bdcd190cdb3d8d35cfad7f8ea17aa7170eb301001c3a2d',
    'DyadicSquareBridge7759': '834cc1002a8f78b0894a863fde8de6b82865f94eb9cb42baed590025a5bd2c00',
}
GENERIC = {'fraction_free_interval_lower', 'dyadic_interval_certificate'}
ALL_NAMES = GENERIC | {'interval_certificate'}
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}


def sha(data):
    return hashlib.sha256(data).hexdigest()


def invoke(label, command, env):
    started = time.monotonic()
    proc = subprocess.run(command, cwd=BUILD, env=env, capture_output=True, timeout=180)
    (HERE / (label + '.stdout')).write_bytes(proc.stdout)
    (HERE / (label + '.stderr')).write_bytes(proc.stderr)
    row = dict(command=command, cwd=str(BUILD), exit_code=proc.returncode,
        elapsed_seconds=time.monotonic() - started,
        stdout_file=label + '.stdout', stderr_file=label + '.stderr',
        stdout_sha256=sha(proc.stdout), stderr_sha256=sha(proc.stderr))
    (HERE / (label + '.command.json')).write_text(json.dumps(row, indent=2) + '\n')
    if proc.returncode or proc.stderr:
        raise RuntimeError(json.dumps(row) + '\n' + proc.stdout.decode() + proc.stderr.decode())
    return row, proc.stdout


def main():
    BUILD.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ)
    env['PATH'] = str(BIN) + ':' + env['PATH']
    env['LEAN_PATH'] = str(BUILD)
    version = subprocess.check_output([str(BIN / 'lean'), '--version'],
        env=env, text=True).strip()
    assert '4.33.1' in version and '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in version
    target = SOURCE.read_bytes()
    text = target.decode()
    assert set(re.findall(r'^theorem (\w+)', text, re.M)) == ALL_NAMES
    assert not re.search(r'\b(?:sorry|admit|axiom|unsafe)\b', text)
    body = text.split('set_option autoImplicit false', 1)[1].split('-- ACTUAL_CODE_ASSEMBLY', 1)[0]
    fragment = ('import DyadicSquareBridge7759\n\n'
        '/-! Exact generic arithmetic section only; actual-code assembly is excluded. -/\n\n'
        'set_option autoImplicit false' + body + '\nend EndpointRegularityCertificate7759\n\n' +
        ''.join('#print axioms EndpointRegularityCertificate7759.' + name + '\n'
                for name in sorted(GENERIC)))
    assert set(re.findall(r'^theorem (\w+)', fragment, re.M)) == GENERIC
    (BUILD / 'StdArithmetic.lean').write_text(fragment)
    commands, sources = [], []
    output = b''
    for name in list(DEPENDENCIES) + ['StdArithmetic']:
        if name in DEPENDENCIES:
            data = (ROOT / 'lemmas' / (name + '.lean')).read_bytes()
            assert sha(data) == DEPENDENCIES[name]
            (BUILD / (name + '.lean')).write_bytes(data)
        else:
            data = fragment.encode()
        command = [str(BIN / 'lean'), '-j1', '-DElab.async=false', '-DwarningAsError=true',
            '-DautoImplicit=false', '-DrelaxedAutoImplicit=false', '--json',
            '-o', name + '.olean', name + '.lean']
        row, output = invoke('native-' + name, command, env)
        for line in output.decode().splitlines():
            assert json.loads(line)['severity'] == 'information'
        commands.append(row)
        sources.append(dict(module=name, bytes=len(data), source_sha256=sha(data),
            object_sha256=sha((BUILD / (name + '.olean')).read_bytes())))
    audits = {}
    for line in output.decode().splitlines():
        data = json.loads(line)['data']
        match = re.fullmatch(r"'EndpointRegularityCertificate7759\.([A-Za-z0-9_]+)' "
            r"(?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])", data)
        assert match, data
        deps = {x.strip() for x in (match[2] or '').split(',') if x.strip()}
        assert match[1] not in audits and deps <= ALLOWED
        audits[match[1]] = sorted(deps)
    assert set(audits) == GENERIC
    kernel, output = invoke('native-StdArithmetic-kernel',
        [str(BIN / 'leanchecker'), 'StdArithmetic'], env)
    assert not output
    assert SOURCE.read_bytes() == target
    receipt = dict(session='sess-20261211-2243-7759',
        observed_utc=datetime.now(timezone.utc).isoformat(), lean_version=version,
        scope='Exact generic arithmetic section only, compiled with unchanged real Std dependencies.',
        candidate_source='lemmas/EndpointRegularityCertificate7759.lean',
        candidate_bytes=len(target), candidate_sha256=sha(target),
        candidate_public_theorems=sorted(ALL_NAMES),
        verified_public_theorems=sorted(GENERIC),
        actual_code_status='PENDING_GENUINE_IMPORT_VERIFICATION',
        std_arithmetic_success=True, sources=sources, compile_commands=commands,
        separate_kernel_replay=kernel, named_axioms=audits)
    (HERE / 'std-arithmetic-receipt.json').write_text(json.dumps(receipt, indent=2) + '\n')
    print(json.dumps(dict(candidate_sha256=sha(target), verified=sorted(GENERIC),
        kernel_exit=kernel['exit_code'], actual_code_status=receipt['actual_code_status'])))


if __name__ == '__main__':
    main()
