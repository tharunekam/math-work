"""Build the exact cached-seed conditional root from 53 pinned sources on a fresh runner."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time
from zipfile import ZipFile


HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2] / 'hosted'))
import compact_link as canonical


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def dump(path, data):
    path.write_text(json.dumps(data, indent=2) + '\n')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('stage', type=Path)
    parser.add_argument('formal', type=Path)
    parser.add_argument('upstream', type=Path)
    args = parser.parse_args()
    stage, formal, upstream = (p.resolve() for p in [args.stage, args.formal, args.upstream])
    stage.mkdir(parents=True, exist_ok=True)
    report = stage / 'report'
    lib = stage / 'modules'
    for folder in [report, lib]:
        folder.mkdir(exist_ok=True)
    archive = HERE / 'canonical-sources.zip'
    if sha(archive) != '6ef9acbf8ba2b7fe99b1d7ed2170051b9a1c6486cea8ab7b4ed98dfa06dffbc1':
        raise ValueError('Incorrect source archive')
    with ZipFile(archive) as source:
        manifest = json.loads(source.read('manifest.json'))
        modules = manifest['modules']
        order = [*modules, 'SeededCanonical']
        if len(order) != 53 or set(source.namelist()) != {'manifest.json', *(n + '.lean' for n in order)}:
            raise ValueError('Unexpected source inventory')
        for name in order:
            file = lib / (name + '.lean')
            file.write_bytes(source.read(file.name))
            expected = (modules[name]['source'] if name in modules else manifest['conditional_root_source_sha256'])
            if sha(file) != expected:
                raise ValueError('Invalid source for ' + name)
    with tempfile.TemporaryDirectory(dir=stage) as temp:
        pins = canonical.restore_canonical(stage, Path(temp))
    prerequisites = canonical.verify_canonical(stage)
    canonical.verify_source_checkouts(upstream, formal, prerequisites)
    lean = subprocess.check_output(['elan', 'which', 'lean'], cwd=formal, text=True).strip()
    version = subprocess.check_output([lean, '--version'], text=True).strip()
    if version != prerequisites['toolchain']:
        raise ValueError('Compiler differs from the pinned original')
    lake_path = subprocess.check_output(['lake','env','printenv','LEAN_PATH'],cwd=formal,text=True).strip()
    full = [str(lib), str(stage / 'canonical'), *(str((formal / p).resolve()) for p in lake_path.split(':') if p)]
    receipts = []
    result = {'candidate_sha256': manifest['candidate_sha256'], 'pins': pins,
              'statement': 'W40SeededCheck.closed = true → OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1',
              'lean_version': version, 'official_single_file_checker': False, 'modules': receipts}
    for name in order:
        cmd = [lean, '-j1', '-DElab.async=false', '-s', '131072', '-o', name + '.olean', name + '.lean']
        start = time.monotonic()
        source_env = dict(os.environ, LEAN_PATH=os.pathsep.join(full) if name == 'SeededCanonical' else str(lib))
        run = subprocess.run(cmd, cwd=lib, env=source_env, text=True, capture_output=True)
        row = {'module': name, 'command': cmd, 'exit_code': run.returncode,
               'elapsed_seconds': round(time.monotonic() - start, 3), 'stdout': run.stdout,
               'stderr': run.stderr, 'source_sha256': sha(lib / (name + '.lean'))}
        if run.returncode == 0:
            row['olean_sha256'] = sha(lib / (name + '.olean'))
        receipts.append(row)
        dump(report / 'seeded-canonical.json', result)
        if run.returncode or run.stderr or 'warning:' in run.stdout or 'sorryAx' in run.stdout:
            raise RuntimeError(f'{name} failed. Inspect seeded-canonical.json')
        print(name, row['elapsed_seconds'], flush=True)
    expected = [f"'W40SeededCover.{n}' depends on axioms: [propext, Classical.choice, Quot.sound]"
                for n in ['exactTarget', 'ofClosed']]
    if row['stdout'].strip().splitlines() != expected:
        raise ValueError('Conditional canonical kernel audit differs')
    for suffix in ['lean', 'olean']:
        shutil.copyfile(lib / ('SeededCanonical.' + suffix), report / ('SeededCanonical.' + suffix))


if __name__ == '__main__':
    main()
