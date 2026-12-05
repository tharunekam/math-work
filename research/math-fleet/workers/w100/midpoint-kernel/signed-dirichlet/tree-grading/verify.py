"""Replay both the exact Jones-module and the self-contained tree-grading proof."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import time

ROOTS = ['product_degree', 'collect_rescale', 'differentiate_rescale', 'dirichlet_rescale',
         'atTime_rescale', 'productTerm_rescale', 'applyProduct_rescale', 'forcing_rescale',
         'path_steps_rescale', 'signedPaths_rescale', 'signed_projection', 'midpoint_projection',
         'midpoint_odd_vanishes', 'midpoint_even_doubles']
PIN = '819816b2e0a3bf405af45ae5c7af2491d8f5bee6'


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def audit_source(module, roots):
    return 'import ' + module + '\n' + ''.join(
        '#print axioms EuclideanMidpointRigidity.Jet.TreeGrading.' + name + '\n' for name in roots)


def run(lean, args, root, env, source=None):
    start = time.monotonic()
    p = subprocess.run([str(lean), '-j1', *args], cwd=root, env=env, input=source,
                       text=True, capture_output=True)
    log = p.stdout + p.stderr
    if p.returncode or 'error:' in log or 'sorryAx' in log:
        raise RuntimeError(log)
    return round(time.monotonic() - start, 3), log


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--lean', type=Path, required=True)
    ap.add_argument('--directory', type=Path, default=Path(__file__).resolve().parent)
    ap.add_argument('--mode', choices=['standalone', 'modular'], default='standalone')
    ap.add_argument('--result', type=Path, required=True)
    args = ap.parse_args()
    root = args.directory.resolve(); lean = args.lean.resolve()
    version = subprocess.check_output([str(lean), '--version'], text=True).strip()
    if PIN not in version:
        raise ValueError(version)
    env = dict(os.environ, LEAN_PATH=str(root))
    modules = (['SignedTreeHomogeneity'] if args.mode == 'standalone' else
               ['SignedDirichletAlgebra', 'DirichletNormalizer', 'DirichletMonomial',
                'TreeGrading', 'TreeTransport', 'TreeIntegration', 'TreeProduct', 'TreeForcing', 'TreeParity',
                'SignedTableLiterals', 'TabulatedParity'])
    roots = ROOTS if args.mode == 'standalone' else ROOTS + ['all_tabulated_forces']
    records = []
    for name in modules:
        src = root / (name+'.lean'); obj = root / (name+'.olean')
        secs, log = run(lean, ['-o', obj.name, src.name], root, env)
        records.append({'module':name, 'source_sha256':digest(src), 'source_bytes':src.stat().st_size,
                        'olean_sha256':digest(obj), 'olean_bytes':obj.stat().st_size, 'seconds':secs})
    secs, log = run(lean, ['--json', '--stdin'], root, env, audit_source(modules[-1], roots))
    entries = [json.loads(line) for line in log.splitlines() if line]
    messages = [' '.join(entry['data'].split()) for entry in entries if entry['severity'] == 'information']
    if len(messages)!=len(roots):
        raise ValueError(messages)
    for name, message in zip(roots, messages):
        if ('.TreeGrading.' + name + "'") not in message:
            raise ValueError(message)
        if 'depends on axioms: [' in message:
            deps = message.rsplit('[',1)[-1].rstrip(']').split(', ')
            if set(deps) - {'propext','Classical.choice','Quot.sound'}:
                raise ValueError(message)
        elif 'does not depend on any axioms' not in message:
            raise ValueError(message)
    args.result.write_text(json.dumps({'lean':version,'mode':args.mode, 'modules':records,
         'fresh_seconds':secs,'audited_declarations':len(roots),'fresh_axioms':messages},indent=2)+'\n')
    print(args.mode, len(modules), len(messages), secs)


if __name__ == '__main__':
    main()
