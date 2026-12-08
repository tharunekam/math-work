"""Rebuild all 263 route exclusions and independently replay the Lean kernel."""

import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
BASE_MODULES = [
    'PrimeCertificateCore', 'PrimeCertificateQuadratic', 'PrimeCertificateCounting',
    'PrimeCertificateQuadraticSound', 'PrimeCertificateScalarSound', 'PartitionTailCertificate',
]
LEAN_COMMIT = '819816b2e0a3bf405af45ae5c7af2491d8f5bee6'

def load_generator(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def replay(fleet_root, stage, split_seed=False):
    route_files = fleet_root / 'verification/erdos1052/level18-cross-seed/extended/routes'
    table = route_files.parent / 'certificates.json'
    stage.mkdir(parents=True, exist_ok=True)
    receipts = []
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(stage), os.environ.get('LEAN_PATH', '')]))
    def run(args):
        result = subprocess.run(args, cwd=stage, env=env, capture_output=True, text=True)
        receipts.append(dict(command=args, exit=result.returncode, stdout=result.stdout, stderr=result.stderr))
        (stage/'replay.json').write_text(json.dumps(receipts, indent=2)+'\n')
        if result.returncode:
            sys.stderr.write(result.stdout + result.stderr)
            result.check_returncode()
        return result.stdout
    if LEAN_COMMIT not in run(['lean', '--version']):
        raise RuntimeError('Use the pinned Lean 4.33.1 release for this replay.')
    generate_primes = load_generator('render_primes', HERE/'render_primes.py')
    generate_domains = load_generator('render_domains', HERE/'render_domains.py')
    for m in ['Level18RouteCriterion', 'ExtendedSeed53']:
        shutil.copy2(fleet_root/'lemmas'/f'{m}.lean', stage)
    # The existing fleet generator emits its public table and all independent route blocks.
    run([sys.executable, str(route_files/'render_routes.py'), str(table), str(stage)])
    manifest = json.loads((HERE/'support-source.json').read_text())
    for name, digest in manifest['members'].items():
        path = HERE/'support'/name
        if sha(path) != digest:
            raise ValueError(f'{name} differs from the bound Lucas source')
        shutil.copy2(path, stage)
    for m in ['Extended53RoutePrimeSupport', 'Extended53RouteSeedBridge', 'Extended53CanonicalDivisors', 'Extended53OrdinaryExclusions']:
        attempt = HERE / (m+'.lean')
        if not attempt.is_file():
            attempt = fleet_root / 'lemmas' / (m+'.lean')
        shutil.copy2(attempt,stage)
    seed_modules = ['ExtendedSeed53']
    if split_seed:
        seed_renderer = load_generator('render_seed_blocks', HERE/'render_seed_blocks.py')
        seed_renderer.render(fleet_root/'lemmas/ExtendedSeed53.lean',stage)
        seed_modules = ['Extended53SeedCore', *[f'Extended53SeedBlock{i:02}' for i in range(22)], 'ExtendedSeed53']
    last = generate_primes.source(table,stage)
    generate_domains.render(table,stage,stage)
    if sha(stage/'Extended53RoutePrimeDomain.lean') != sha(fleet_root/'lemmas'/'Extended53RoutePrimeDomain.lean'):
        raise ValueError('Generated prime-domain proof differs from the checked source')
    names = ['Level18RouteCriterion', *[f'Level18RouteBlock{i:02}' for i in range(22)],
             *[f'Level18RouteSection{i}' for i in range(4)], 'Extended53Routes', *seed_modules,
             *BASE_MODULES, 'Extended53RouteSeedBridge','Extended53RoutePrimeSupport',
             *[f'Extended53PrimeFacts{i}' for i in range(last+1)],
             *[f'Extended53OrdinaryPart{i}' for i in range(4)], 'Extended53RoutePrimeDomain',
             'Extended53CanonicalDivisors', 'Extended53OrdinaryExclusions']
    for name in names:
        print(name, flush=True)
        run(['lean','-j1','-DElab.async=false','-DwarningAsError=true','-o',name+'.olean',name+'.lean'])
        run(['leanchecker','--verbose',name])
    shutil.copy2(HERE/'OrdinaryAudit.lean',stage)
    axioms = run(['lean','-j1','-DwarningAsError=true','OrdinaryAudit.lean'])
    # Each named theorem must have one complete report using the stock axiom list.
    names = [line.split()[-1] for line in (stage/'OrdinaryAudit.lean').read_text().splitlines()
             if line.startswith('#print axioms ')]
    lines = axioms.strip().splitlines()
    if len(lines) != len(names):
        raise ValueError(axioms)
    for name, line in zip(names, lines):
        if line == f"'{name}' does not depend on any axioms":
            continue
        prefix = f"'{name}' depends on axioms: ["
        allowed = {'propext', 'Classical.choice', 'Quot.sound'}
        if not line.startswith(prefix) or not line.endswith(']') or set(line[len(prefix):-1].split(', ')) - allowed:
            raise ValueError(line)

if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('fleet_root', type=Path)
    parser.add_argument('stage', type=Path)
    parser.add_argument('--split-seed', action='store_true', help='Check the same 263 seed computations in 22 independent blocks.')
    args=parser.parse_args()
    replay(args.fleet_root.resolve(), args.stage.resolve(), args.split_seed)
