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

def replay(fleet_root, stage):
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
    for m in ['Extended53RoutePrimeSupport', 'Extended53RouteSeedBridge']:
        shutil.copy2(fleet_root/'lemmas'/(m+'.lean'),stage)
    last = generate_primes.source(table,stage)
    generate_domains.render(table,stage,stage)
    names = ['Level18RouteCriterion', *[f'Level18RouteBlock{i:02}' for i in range(22)],
             *[f'Level18RouteSection{i}' for i in range(4)], 'Extended53Routes', 'ExtendedSeed53',
             *BASE_MODULES, 'Extended53RouteSeedBridge','Extended53RoutePrimeSupport',
             *[f'Extended53PrimeFacts{i}' for i in range(last+1)],
             *[f'Extended53OrdinaryPart{i}' for i in range(4)], 'Extended53RoutePrimeDomain']
    for name in names:
        print(name, flush=True)
        run(['lean','-j1','-DElab.async=false','-DwarningAsError=true','-o',name+'.olean',name+'.lean'])
        run(['leanchecker','--verbose',name])
    source = 'import Extended53RoutePrimeDomain\n\n/-! Audit the canonical seed correspondence and the finite-domain implication. -/\n'
    source += '\n'.join('#print axioms '+n for n in [
        'Extended53RouteSeedBridge.seed_table','Extended53RouteSeedBridge.component',
        'Extended53RoutePrimeDomain.ordinary','Extended53RoutePrimeDomain.exclusions'])+'\n'
    (stage/'OrdinaryAudit.lean').write_text(source)
    axioms = run(['lean','-j1','-DwarningAsError=true','OrdinaryAudit.lean'])
    if 'sorryAx' in axioms:
        raise ValueError(axioms)

if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('fleet_root', type=Path)
    parser.add_argument('stage', type=Path)
    args=parser.parse_args()
    replay(args.fleet_root.resolve(), args.stage.resolve())
