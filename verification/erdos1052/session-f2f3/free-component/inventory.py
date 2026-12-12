#!/usr/bin/env python3
"""Prepare exact source inventory; never create the triggering launch.json."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess

HERE = Path(__file__).resolve().parent
ROOTS = ['lemmas.FreeComponentF2f3.' + x for x in ['Component', 'Supply', 'Ambient', 'Assembly']]

def git(repo, *args):
    return subprocess.check_output(['git', '-C', str(repo), *args])

def imports(text):
    return [m for line in text.splitlines() if (match := re.match(r'^\s*import\s+(.+)$', line))
            for m in match[1].split('--')[0].split()]

def public_names(text):
    return [('FreeComponentF2f3.' + m[1], m[0]) for m in re.findall(
        r'^(?:@\[[^\n]*\]\s*)?(?:noncomputable\s+)?(def|theorem|lemma)\s+([A-Za-z0-9_\']+)', text, re.M)]

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--repo', type=Path, default=HERE.parents[3])
    ap.add_argument('--source-commit', required=True)
    ap.add_argument('--phase', choices=['development', 'final'], default='development')
    ap.add_argument('--output', type=Path, required=True)
    ap.add_argument('--signatures', type=Path)
    ap.add_argument('--roots', nargs='+', choices=['Component','Supply','Ambient','Assembly'], default=['Component','Supply','Ambient','Assembly'])
    args = ap.parse_args()
    if not re.fullmatch('[0-9a-f]{40}', args.source_commit): raise ValueError('full immutable source commit required')
    pins = json.loads((HERE / 'dependencies.json').read_text())
    table = {x['module']: dict(x) for x in pins['dependencies']}
    for name in ['Component', 'Supply', 'Ambient', 'Assembly']:
        mod = 'lemmas.FreeComponentF2f3.' + name
        table[mod] = {'module': mod, 'path': 'lemmas/FreeComponentF2f3/' + name + '.lean', 'owned': True}
    # Previously proved numerical/forest modules are allowed only when actually imported.
    prior = ['Gap','Count','Layers','Order','Rank','Denominator','Product','Quadratic','Subtree','ForestRanks']
    for name in prior:
        mod = 'lemmas.DyadicRankF2f3.' + name
        table[mod] = {'module': mod, 'path': 'lemmas/DyadicRankF2f3/' + name + '.lean', 'owned': False,
                      'original_commit': pins['physical_claim_commit']}
    order, active = [], set()
    def visit(module):
        if module == 'CanonicalR1' or module == 'Init' or module == 'Std' or module == 'Mathlib' or module.startswith('Mathlib.'):
            return
        if module not in table: raise ValueError('unreviewed local import: ' + module)
        if module in active: raise ValueError('cyclic local import: ' + module)
        if any(x['module'] == module for x in order): return
        active.add(module)
        item = dict(table[module]); raw = git(args.repo, 'show', args.source_commit + ':' + item['path'])
        sha = hashlib.sha256(raw).hexdigest()
        if item.get('sha256') and item['sha256'] != sha: raise ValueError('original dependency changed: ' + module)
        if item.get('original_commit'):
            original = git(args.repo, 'show', item['original_commit'] + ':' + item['path'])
            if original != raw: raise ValueError('prior source changed: ' + module)
        item.update(sha256=sha, bytes=len(raw), git_blob=hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest(), imports=imports(raw.decode()))
        if item['owned']:
            names = public_names(raw.decode())
            if not names: raise ValueError('owned source has no public declarations: ' + module)
            item['audited_declarations'] = [x[0] for x in names]
            item['public_theorems'] = [x[0] for x in names if x[1] in ['theorem','lemma']]
        for dep in item['imports']: visit(dep)
        active.remove(module); order.append(item)
    roots = ['lemmas.FreeComponentF2f3.' + name for name in args.roots]
    if args.phase == 'final' and set(roots) != set(ROOTS): raise ValueError('final gate requires all four physical modules')
    for root in roots: visit(root)
    result = {'schema_version': 1, 'session': pins['session'], 'source_commit': args.source_commit,
              'phase': args.phase, 'pins': {k:v for k,v in pins.items() if k != 'dependencies'},
              'dependencies_manifest_sha256': hashlib.sha256((HERE/'dependencies.json').read_bytes()).hexdigest(),
              'roots': roots, 'modules': order, 'signature_sha256': None, 'signature_targets': []}
    if args.signatures:
        raw = args.signatures.read_bytes(); result['signature_sha256'] = hashlib.sha256(raw).hexdigest()
        # The human-reviewed file must name every exact public theorem covered by the final gate.
        result['signature_targets'] = [n for x in order if x['owned'] for n in x['public_theorems']]
    if args.phase == 'final' and not result['signature_sha256']:
        raise ValueError('final phase requires the independently reviewed Signatures.lean')
    args.output.write_text(json.dumps(result, indent=2) + '\n')
    print(json.dumps({'source_commit':args.source_commit,'modules':len(order),'phase':args.phase,
                      'manifest_sha256':hashlib.sha256(args.output.read_bytes()).hexdigest(),
                      'launch_example':{'schema_version':1,'source_commit':args.source_commit,
                                        'phase':args.phase,'manifest_sha256':hashlib.sha256(args.output.read_bytes()).hexdigest()}}))

if __name__ == '__main__': main()
