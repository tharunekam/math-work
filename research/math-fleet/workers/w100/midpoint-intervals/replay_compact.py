"""Kernel-check the compressed spectral certificate conclusions on Lean 4.33.1."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess

PIN = '819816b2e0a3bf405af45ae5c7af2491d8f5bee6'
AXIOMS = '[propext, Classical.choice, Quot.sound]'


def compile_module(lean, directory, source, env):
    object_file = source.with_suffix('.olean')
    temporary = directory / (source.stem + '.pending.olean')
    temporary.unlink(missing_ok=True)
    result = subprocess.run([lean, '-j1', '-o', temporary.name, source.name],
                            cwd=directory, env=env, text=True, capture_output=True)
    message = result.stdout + result.stderr
    if result.returncode or 'sorryAx' in message or 'error:' in message:
        raise RuntimeError(f'{source.name} failed with {result.returncode}\n{message}')
    if not temporary.is_file() or temporary.stat().st_size < 1000:
        raise RuntimeError(f'The compiler did not write a complete object for {source.name}')
    with temporary.open('rb') as stream:
        if stream.read(5) != b'olean':
            raise RuntimeError(f'Invalid Lean object header for {source.name}')
    temporary.replace(object_file)
    return ' '.join(message.split())


def main(lean, directory, cases):
    lean = str(Path(lean).resolve())
    directory = directory.resolve()
    version = subprocess.check_output([lean, '--version'], text=True).strip()
    if PIN not in version:
        raise ValueError(f'Expected catalog Lean 4.33.1 at {PIN}; got {version}')
    env = dict(os.environ, LEAN_PATH=str(directory))
    compile_module(lean, directory, directory/'W100IntervalCommon.lean', env)
    checks = []
    for case in cases:
        parts = sorted(directory.glob(f'W100Proof{case}_*.lean'))
        if len(parts) != 24:
            raise ValueError(f'Expected 24 separate arithmetic proofs for case {case}')
        head = directory / f'W100Data{case}.lean'
        conclusion = directory / f'W100Conclusion{case}.lean'
        for part in [head, *parts]:
            compile_module(lean, directory, part, env)
        message = compile_module(lean, directory, conclusion, env)
        term = f'SpectralAudit.Case{case}.compact_verified'
        probe = subprocess.run([lean, '-j1', '--stdin'], cwd=directory, env=env, text=True,
                               input=f'import {conclusion.stem}\n#print axioms {term}\n',
                               capture_output=True)
        readback = ' '.join((probe.stdout + probe.stderr).split())
        if probe.returncode or message != readback or not readback.endswith(f'depends on axioms: {AXIOMS}'):
            raise RuntimeError(f'Unexpected axiom readback for {conclusion.name}: {readback}')
        checks.append({'case':case, 'source_sha256':hashlib.sha256(conclusion.read_bytes()).hexdigest(),
                       'conclusion':message})
        print(message, flush=True)
    (directory/'compact-verifier-receipt.json').write_text(
        json.dumps({'lean':version, 'cases':checks}, indent=2)+'\n')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('lean')
    parser.add_argument('directory', type=Path)
    parser.add_argument('--cases', nargs='+', type=int, choices=range(1,10), default=list(range(1,10)))
    a = parser.parse_args()
    main(a.lean, a.directory, a.cases)
