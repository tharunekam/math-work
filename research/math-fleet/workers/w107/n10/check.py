"""Stage and check the order-ten EFL candidate with the pinned official checker."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys


WORKSPACE = Path.cwd()
CANONICAL = WORKSPACE / 'canonical'
FORMAL = WORKSPACE / 'formal'
SOURCES = WORKSPACE / 'evidence/research/math-fleet/workers/w107/n10'
RESULTS = WORKSPACE / 'results'
PIN = 'cad8c3f8ec2d63e4ec3afcaf9b23ff2daf129462'
PARENT = 'Erdos19.erdos_19.R1.H1.R1.H1.R1.H1.R1'
PARENT_DIGEST = 'b10775ca2b0b60d80a4d6e76fc77be8bf94183baaa2ad501f8b27818a279deee'
PROOF = Path('proofs') / (PARENT + '.H2.lean')


def git(repo, *args):
    return subprocess.check_output(['git', '-C', repo, *args], text=True).strip()


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def write_json(name, value):
    (RESULTS / name).write_text(json.dumps(value, indent=2) + '\n')


def stage():
    RESULTS.mkdir(exist_ok=True)
    manifest = {'revisions': {}, 'sources': {}}
    for name in ('evidence', 'canonical', 'formal'):
        manifest['revisions'][name] = git(WORKSPACE / name, 'rev-parse', 'HEAD')
    if manifest['revisions']['canonical'] != PIN or manifest['revisions']['evidence'] != os.environ['GITHUB_SHA']:
        raise ValueError('Unexpected repository revision')
    required = [Path('tools/check.sh'), Path('tools/lint.py'), Path('tools/oma_stage.lean'),
                Path('data/catalog.json')]
    chain = [Path('reductions') / ('Erdos19.erdos_19.R1' + '.H1.R1' * i + '.lean') for i in range(4)]
    for path in required + chain:
        blob = git(CANONICAL, 'rev-parse', f'HEAD:{path}')
        if git(CANONICAL, 'hash-object', str(path)) != blob:
            raise ValueError(f'Checkout differs from canonical repository at {path}')
        manifest['sources'][str(path)] = {'gitBlob': blob, 'sha256': digest(CANONICAL / path)}
    if manifest['sources'][str(chain[-1])]['sha256'] != PARENT_DIGEST:
        raise ValueError('Accepted parent reduction digest mismatch')
    if (SOURCES / PROOF).is_file():
        path = PROOF
        mode = 'official'
        dest = CANONICAL / path
        dest.parent.mkdir(exist_ok=True)
    elif (SOURCES / 'Probe.lean').is_file():
        path = Path('Probe.lean')
        mode = 'probe'
        dest = FORMAL / path
    else:
        raise FileNotFoundError('The candidate proof and Probe.lean are both absent')
    shutil.copyfile(SOURCES / path, dest)
    source_hash = digest(SOURCES / path)
    if digest(dest) != source_hash:
        raise ValueError('Staged source differs from worker source')
    manifest.update(mode=mode, input=str(path), inputBytes=dest.stat().st_size, inputSHA256=source_hash)
    write_json('manifest.json', manifest)
    print(json.dumps(manifest, indent=2))


def check():
    manifest = json.loads((RESULTS / 'manifest.json').read_text())
    official = manifest['mode'] == 'official'
    directory = CANONICAL if official else FORMAL
    if digest(directory / manifest['input']) != manifest['inputSHA256']:
        raise ValueError('Input digest changed after staging')
    verdict = RESULTS / 'verdict.json'
    args = (['bash', 'tools/check.sh', str(PROOF), str(verdict)] if official else
            ['lake', 'env', 'lean', '-DwarningAsError=true', 'Probe.lean'])
    env = {**os.environ, 'OMA_FC': str(FORMAL)}
    receipt = {'mode': manifest['mode'], 'inputSHA256': manifest['inputSHA256'],
               'command': args, 'exit': None}
    try:
        with (RESULTS / 'stdout.log').open('wb') as stdout, (RESULTS / 'stderr.log').open('wb') as stderr:
            result = subprocess.run(args, cwd=directory, env=env, stdout=stdout, stderr=stderr)
        receipt['exit'] = result.returncode
        if official and verdict.is_file():
            receipt['officialVerdictSHA256'] = digest(verdict)
            receipt['officialVerdict'] = json.loads(verdict.read_text()).get('verdict')
        result.check_returncode()
        if official and receipt.get('officialVerdict') != 'accepted':
            raise ValueError('Official checker did not produce an accepted verdict')
    finally:
        write_json('check.json', receipt)
        for path in [RESULTS / 'stdout.log', RESULTS / 'stderr.log', verdict, RESULTS / 'check.json']:
            if path.is_file():
                print(path.name, path.read_text(errors='replace'), sep='\n')


if __name__ == '__main__':
    {'stage': stage, 'check': check}[sys.argv[1]]()
