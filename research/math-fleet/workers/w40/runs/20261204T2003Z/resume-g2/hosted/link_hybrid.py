"""Check the reduced W40 root against the upstream H1 using existing checked leaf objects."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
PACKET = HERE.parent
UPSTREAM_MODULE = 'OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1'
AXIOM_OUTPUT = "'W40Hybrid.solution' depends on axioms: [propext, Classical.choice, Quot.sound]"
SOURCE_COMMIT = 'e6897fb04595cc2908f2d5c71ddc4c031bef2adf'
SOURCES = (
    ('reflection/Reflection.lean', 'e272294a5d5f0540adf41d0953544be4721f1229f11e6c2c2dc5000fdc76eeab'),
    ('reflection/Certificate.lean', 'edafd24fcfc641cec023cf8fea7a7dac7b21cc449b47a2e7ff7e383fe2c94038'),
    ('reflection-pairs/Selected61.lean', '2fad4e159a480c421585c63b09abfd94034e58e3fd77c0e849660df6f4ebf678'),
    ('reflection/HybridCover.lean', 'ea7f86f1e3dae6e3bbc0b743c6e715ef43f9e8be961003445f3ff9c41403e98b'),
    ('reflection/HybridRoot.lean', '3f40d64506185b1c20b874a27916bc5d84ccb1fe725dc0c44fcf610bfcb8eefa'),
    ('reflection/HybridCanonical.lean', 'f1fd99c2ab39ac29e1bb5c9f635c3ade0c16b3ee6f10e1b016ab0cefe4394854'),
)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def restore(shards, output):
    manifest = json.loads((HERE / 'verified-geometric-sources.json').read_bytes())['module_files']
    prefix = 'import W40Leaf'
    root = (PACKET / 'reflection/HybridRoot.lean').read_text()
    wanted = {line[len(prefix):] for line in root.splitlines() if line.startswith(prefix)}
    if len(wanted) != 95:
        raise ValueError('Expected 95 distinct original leaves')
    retained = {}
    base_hash = None
    groups = sorted(shards.glob('w40-geometry-leaves-*'))
    if len(groups) != 12:
        raise ValueError('Expected the twelve original shard artifacts')
    for group in groups:
        lib = group / 'build'
        rec = group / 'receipts'
        base = json.loads((rec / 'base.json').read_bytes())
        base_src = lib / 'W40SemanticBase.lean'
        base_obj = lib / 'W40SemanticBase.olean'
        if (base['exit_code'] != 0 or digest(base_src) != base['source_sha256'] or
                digest(base_obj) != base['olean_sha256'] or base['source_sha256'] != manifest[base_src.name]):
            raise ValueError('Base receipt mismatch')
        if base_hash is None:
            base_hash = base['olean_sha256']
            os.link(base_obj, output / base_obj.name)
        if base_hash != base['olean_sha256']:
            raise ValueError('Inconsistent semantic base across shards')
        for receipt in rec.glob('n*.json'):
            node = receipt.stem
            if node not in wanted:
                continue
            row = json.loads(receipt.read_bytes())
            source = lib / ('W40Leaf' + node + '.lean')
            obj = source.with_suffix('.olean')
            if (node in retained or row['exit_code'] != 0 or row['base_olean_sha256'] != base_hash or
                    digest(source) != row['generated_sha256'] or row['generated_sha256'] != manifest[source.name] or
                    digest(obj) != row['olean_sha256']):
                raise ValueError('Leaf receipt mismatch: ' + node)
            os.link(obj, output / obj.name)
            retained[node] = {'source_sha256': row['generated_sha256'], 'olean_sha256': row['olean_sha256']}
    if set(retained) != wanted:
        raise ValueError('Missing retained leaves')
    return {'geometry_run': 47439512078, 'base_olean_sha256': base_hash, 'leaves': retained}


def main():
    fc, upstream, shards, stage = map(lambda arg: Path(arg).resolve(), sys.argv[1:])
    lib = stage / 'objects'
    report = stage / 'report'
    canonical = stage / 'canonical'
    for directory in (lib, report, canonical):
        directory.mkdir(parents=True, exist_ok=True)
    restored = restore(shards, lib)
    (report / 'retained-leaves.json').write_text(json.dumps(restored, indent=2) + '\n')
    lean = subprocess.check_output(['elan', 'which', 'lean'], text=True, cwd=fc).strip()
    version = subprocess.check_output([lean, '--version'], text=True).strip()
    paths = subprocess.check_output(['lake', 'env', 'printenv', 'LEAN_PATH'], text=True, cwd=fc).strip()
    imported = [str((fc / path).resolve()) for path in paths.split(os.pathsep) if path]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(lib), str(canonical), *imported]))
    subprocess.run([sys.executable, str(HERE / 'canonical_prerequisites.py'), str(upstream), str(fc), lean,
                    str(canonical)], env=env, check=True)
    result = {'toolchain': version, 'source_commit': SOURCE_COMMIT, 'canonical_module': UPSTREAM_MODULE,
              'retained_leaves': len(restored['leaves']), 'reflected_pairs': 61, 'official_checker': False,
              'modules': []}
    for path, expected in SOURCES:
        source = PACKET / path
        if digest(source) != expected:
            raise ValueError('Source digest mismatch: ' + path)
        shutil.copyfile(source, lib / source.name)
        obj = source.with_suffix('.olean').name
        command = [lean, '-j1', '-DElab.async=false', '-s', '131072', '-o', obj, source.name]
        start = time.monotonic()
        r = subprocess.run(command, cwd=lib, env=env, capture_output=True, text=True)
        row = {'source': path, 'source_sha256': expected, 'command': command, 'exit_code': r.returncode,
               'stdout': r.stdout, 'stderr': r.stderr, 'seconds': round(time.monotonic() - start, 3)}
        if r.returncode == 0:
            row['olean_sha256'] = digest(lib / obj)
            shutil.copyfile(lib / obj, report / obj)
        result['modules'].append(row)
        (report / 'checks.json').write_text(json.dumps(result, indent=2) + '\n')
        if r.returncode != 0 or 'warning:' in r.stdout + r.stderr or 'sorryAx' in r.stdout + r.stderr:
            raise RuntimeError(json.dumps(row))
    shutil.copyfile(lib / 'HybridCanonical.lean', report / 'HybridCanonical.lean')
    if result['modules'][-1]['stdout'].strip() != AXIOM_OUTPUT:
        raise ValueError('Unexpected canonical axiom audit')
    print(AXIOM_OUTPUT, flush=True)


if __name__ == '__main__':
    main()
