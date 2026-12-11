#!/usr/bin/env python3
"""Rebuild immutable finite dependencies, then compile and replay the dyadic bridge."""
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[5]
BUILD = HERE / 'build'
BIN = Path('/workspace/scratch/1ed1e22d0b24/lean-runtime/lean-4.33.1-linux/bin')
BASE = 'e10a11db3297ed41f53639df3b38ed49c047f42f'
MODULE = 'DyadicSquareBridge7759'
DEPENDENCIES = ['DyadicShellIdentity7759', 'FiniteSquareTelescoping7759']
EXPECTED = {
    'prefix_eq_sumThrough', 'scaled_term_factor', 'scaled_prefix',
    'scaled_prefix_at_horizon', 'scaled_prefix_before', 'before_at_horizon',
    'scaled_product', 'square_step_exact', 'square_step_bounds',
    'interval_bounds', 'interval_difference_bounds', 'horizon_difference_bounds',
    'empty_interval', 'zero_profile',
}
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}

def sha(data):
    return hashlib.sha256(data).hexdigest()

def git(*args):
    return subprocess.check_output(['git', *args], cwd=ROOT)

def invoke(label, command, env):
    start = time.monotonic()
    p = subprocess.run(command, cwd=BUILD, env=env,
                       stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=180)
    (HERE / (label + '.stdout')).write_bytes(p.stdout)
    (HERE / (label + '.stderr')).write_bytes(p.stderr)
    row = dict(command=command, cwd=str(BUILD), exit_code=p.returncode,
        elapsed_seconds=time.monotonic() - start, stdout_file=label + '.stdout',
        stderr_file=label + '.stderr', stdout_sha256=sha(p.stdout), stderr_sha256=sha(p.stderr))
    (HERE / (label + '.command.json')).write_text(json.dumps(row, indent=2) + '\n')
    if p.returncode:
        raise RuntimeError(json.dumps(row) + '\n' + p.stdout.decode() + p.stderr.decode())
    assert not p.stderr
    return row, p.stdout

def main():
    BUILD.mkdir(exist_ok=True)
    env = dict(os.environ)
    env['PATH'] = str(BIN) + ':' + env['PATH']
    env['LEAN_PATH'] = str(BUILD)
    version = subprocess.check_output([str(BIN / 'lean'), '--version'], env=env, text=True).strip()
    assert '4.33.1' in version and '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in version
    target_source = (ROOT / 'lemmas' / (MODULE + '.lean')).read_bytes()
    assert set(re.findall(rb'^theorem ([A-Za-z0-9_]+)', target_source, re.MULTILINE)) == {
        name.encode() for name in EXPECTED}
    assert not re.search(rb'\b(?:sorry|admit|axiom|unsafe)\b', target_source)
    compiles = []
    sources = []
    target_stdout = b''
    for name in DEPENDENCIES + [MODULE]:
        relative = 'lemmas/' + name + '.lean'
        data = (ROOT / relative).read_bytes()
        if name in DEPENDENCIES:
            assert data == git('show', BASE + ':' + relative), name
        (BUILD / (name + '.lean')).write_bytes(data)
        cmd = [str(BIN / 'lean'), '-j1', '-DElab.async=false', '-DwarningAsError=true',
               '-DautoImplicit=false', '-DrelaxedAutoImplicit=false', '--json',
               '-o', name + '.olean', name + '.lean']
        command, output = invoke('native-' + name, cmd, env)
        for line in output.decode().splitlines():
            row = json.loads(line)
            assert row['severity'] == 'information', row
        compiles.append(command)
        sources.append(dict(module=name, source=relative, bytes=len(data), source_sha256=sha(data),
            source_git_blob=git('hash-object', relative).decode().strip(),
            object_sha256=sha((BUILD / (name + '.olean')).read_bytes()),
            dependency_commit=BASE if name in DEPENDENCIES else None))
        if name == MODULE:
            target_stdout = output
    audits = {}
    for line in target_stdout.decode().splitlines():
        row = json.loads(line)
        match = re.fullmatch(r"'DyadicSquareBridge7759\.([A-Za-z0-9_]+)' "
            r"(?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])", row['data'])
        assert match, row
        deps = {s.strip() for s in (match[2] or '').split(',') if s.strip()}
        assert match[1] not in audits and deps <= ALLOWED
        audits[match[1]] = sorted(deps)
    assert set(audits) == EXPECTED
    kernel, stdout = invoke('native-kernel-replay', [str(BIN / 'leanchecker'), MODULE], env)
    assert not stdout
    assert target_source == (ROOT / 'lemmas' / (MODULE + '.lean')).read_bytes()
    receipt = dict(session='sess-20261211-2243-7759', observed_utc=datetime.now(timezone.utc).isoformat(),
        git_claim_commit=git('rev-parse', 'HEAD').decode().strip(), immutable_dependency_commit=BASE,
        scope='Finite common-denominator dyadic square bounds, with exact prefix indexing; no rational casts, asymptotics, or registered H2 proof.',
        lean_version=version, lean_path=str(BUILD), sources=sources, compile_commands=compiles,
        separate_kernel_replay=kernel, named_axioms=audits, success=True)
    (HERE / 'receipt.json').write_text(json.dumps(receipt, indent=2) + '\n')
    print(json.dumps(receipt, indent=2))

if __name__ == '__main__':
    main()
