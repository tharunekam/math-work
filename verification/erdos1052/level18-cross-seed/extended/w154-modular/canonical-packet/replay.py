"""Rebuild the exact 263-cofactor subtheorem from SHA-bound Lean source files."""

import argparse
import hashlib
import gzip
import json
import os
import re
from pathlib import Path
import subprocess
import tarfile


HERE = Path(__file__).resolve().parent
AUDIT = "'Extended53.exclusions' depends on axioms: [propext, Classical.choice, Quot.sound]"


def digest(data):
    return hashlib.sha256(data).hexdigest()


def unpack(stage, manifest):
    archive = HERE / 'sources.tar.gz'
    if digest(archive.read_bytes()) != manifest['archive_sha256']:
        raise ValueError('Source archive SHA-256 mismatch')
    expected = manifest['source_sha256']
    with tarfile.open(archive, 'r:gz') as main:
        members = main.getmembers()
        if [m.name for m in members] != list(expected):
            raise ValueError('Source list or topological order differs from the manifest')
        for m in members:
            relative = Path(m.name)
            if not m.isfile() or relative.is_absolute() or '..' in relative.parts:
                raise ValueError(f'Unexpected archive entry {m.name}')
            data = main.extractfile(m).read()
            target = stage / relative
            if digest(data) != expected[m.name]:
                raise ValueError(f'Unexpected SHA-256 for {m.name}')
            if target.exists() and target.read_bytes() != data:
                raise ValueError(f'Existing source differs: {target}')
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(data)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('stage', type=Path)
    parser.add_argument('--unpack-only', action='store_true')
    parser.add_argument('--resume', action='store_true', help='Reuse successful hash-verified compilation outputs from this replay directory')
    parser.add_argument('--public-map', type=Path,
                        help='Optional pinned Lean ModuleSetup JSON, with genuine external importArts')
    parser.add_argument('--kernel', choices=['all', 'final', 'none'], default='final')
    args = parser.parse_args()
    stage = args.stage.resolve()
    stage.mkdir(parents=True, exist_ok=True)
    manifest = json.loads((HERE / 'manifest.json').read_text())
    unpack(stage, manifest)
    if args.unpack_only:
        print(f"Validated {manifest['source_count']} Lean sources")
        return
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(stage), os.environ.get('LEAN_PATH', '')]))
    log = stage / 'replay.json'
    checks = json.loads(log.read_text()) if args.resume and log.is_file() else []
    previous = {r['module']: r for r in checks if r.get('olean_sha256') and r['exit'] == 0}

    def run(command, module=None):
        proc = subprocess.run(command, cwd=stage, env=env, capture_output=True, text=True)
        checks.append(dict(module=module, command=command, exit=proc.returncode,
                           stdout=proc.stdout, stderr=proc.stderr))
        if proc.returncode == 0 and '-o' in command:
            obj = stage / command[command.index('-o') + 1]
            checks[-1]['olean_sha256'] = digest(obj.read_bytes())
            checks[-1]['private_sha256'] = digest(Path(str(obj) + '.private').read_bytes())
        (stage / 'replay.json').write_text(json.dumps(checks, indent=2) + '\n')
        if proc.returncode:
            raise RuntimeError(f'{command} returned {proc.returncode}\n{proc.stdout}{proc.stderr}')
        return proc.stdout

    if manifest['lean_commit'] not in run(['lean', '--version']):
        raise RuntimeError('Lean release mismatch')
    setup = json.loads(args.public_map.read_text()) if args.public_map else None
    external = dict(setup['importArts']) if setup else {}
    with gzip.open(HERE / 'package-scopes.json.gz', 'rt') as stream:
        scopes = json.load(stream)
    core_packages = {'Lean', 'Init', 'Std', 'Lake', 'LakeMain', 'LeanIR', 'LeanChecker'}
    local = {}
    math_modules = set()
    if setup:
        setup['options'] = {}
    for relative in manifest['source_sha256']:
        stem = relative[:-len('.lean')]
        module = stem.replace('/', '.').replace('.1052', '.«1052»')
        dependencies = re.findall(r'(?m)^(?:public )?import (\S+)', (stage / relative).read_text())
        if any(n.startswith('Mathlib.') or n in math_modules for n in dependencies):
            math_modules.add(module)
        command = ['lean', '-j1', '-DElab.async=false', '-DwarningAsError=true']
        if setup:
            module_external = {}
            if module in math_modules:
                scope = set(scopes[module])
                module_external = {k: v for k, v in external.items() if k in scope or k.split('.')[0] in core_packages}
            setup['importArts'] = {**module_external, **local}
            setup['name'] = module
            path = stage / 'current-module.setup.json'
            path.write_text(json.dumps(setup))
            command.append('--setup=' + str(path))
        command.extend(['-o', stem + '.olean', relative])
        record = previous.get(module)
        obj = stage / (stem + '.olean')
        private = stage / (stem + '.olean.private')
        if record and obj.is_file() and private.is_file() and digest(obj.read_bytes()) == record['olean_sha256'] and digest(private.read_bytes()) == record['private_sha256']:
            output = record['stdout']
        else:
            output = run(command, module)
        if module == 'Extended53CanonicalAudit' and output.strip() != AUDIT:
            raise ValueError(output)
        if setup:
            file = str(stage / stem)
            local[module] = [[file + '.olean'], [file + '.ir.sig', file + '.ir']]
        if args.kernel == 'all' or (args.kernel == 'final' and module == 'Extended53CanonicalExclusions'):
            run(['leanchecker', '--verbose', module], module)
        print(module, flush=True)


if __name__ == '__main__':
    main()
