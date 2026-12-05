"""Expand the 15 even-parity profiles into independently checkable Lean modules."""
import argparse
import json
from itertools import product
from pathlib import Path

LENGTH = 132
PRIMES = tuple(p for p in range(2, 62) if all(p % d for d in range(2, p)))
LEAVES_PER_MODULE = 4
NAMESPACE = 'Fleet687.Exact61'
OPTIONS = 'set_option Elab.async false\nset_option maxHeartbeats 200000000\nset_option maxRecDepth 100000'


def literal(pairs):
    return '[' + ', '.join(f'({p},{r})' for p, r in pairs) + ']'


def name(fixed):
    return 'blocked_' + '_'.join(f'p{p}r{r}' for p, r in fixed)


def module(out, stem, imports, declarations):
    header = ['prelude', *(f'import {m}' for m in imports), '', f'namespace {NAMESPACE}', OPTIONS]
    (out / f'{stem}.lean').write_text(
        '\n'.join(header) + '\n\n' + '\n\n'.join(declarations) + f'\n\nend {NAMESPACE}\n'
    )


def branch(fixed, p):
    cases = '(fun i : Fin 0 => Fin.elim0 i)'
    for r in reversed(range(p)):
        cases = f'(Fin.cases {name(fixed + [(p, r)])} {cases})'
    return (f'theorem {name(fixed)} : BlockedFromPrimes {literal(reversed(fixed))} :=\n'
            f'  blockedFromPrimes_of_all_residues _ {p} (by decide)\n    {cases}')


def leaf(fixed, sites, *, excluded=()):
    used = {p for p, _ in fixed}
    caps = []
    for n, w in sites:
        assert 1 <= n <= LENGTH and w > 0 and all(n % p != r for p, r in fixed)
    for p in PRIMES:
        if p in used:
            continue
        masses = [0] * p
        for n, w in sites:
            masses[n % p] += w
        caps.append((p, max(mass for residue, mass in enumerate(masses) if (p, residue) not in excluded)))
    assert sum(c for _, c in caps) < sum(w for _, w in sites)
    label = name(fixed)
    return (f'private def {label}_phase : Profile := {literal(reversed(fixed))}\n'
            f'private def {label}_sites : Profile := {literal(sites)}\n'
            f'private def {label}_caps : Profile := {literal(caps)}\n'
            f'private theorem {label}_check : BucketOK {label}_phase {label}_sites {label}_caps = true :=\n'
            f'  by decide +kernel\n'
            f'theorem {label} : BlockedFromPrimes {literal(reversed(fixed))} :=\n'
            f'  blockedFromPrimes_of_leaf {label}_phase {label}_sites {label}_caps\n'
            f'    (leafOK_of_bucketOK _ _ _ {label}_check)')


def visit(node, fixed, leaves, branches):
    if 'prime' in node:
        p = node['prime']
        assert p in PRIMES and all(q != p for q, _ in fixed) and len(node['children']) == p
        for r, child in enumerate(node['children']):
            visit(child, fixed + [(p, r)], leaves, branches)
        branches.append(branch(fixed, p))
    else:
        assert node['type'] == 'weights'
        leaves.append(leaf(fixed, sorted(node['sites'])))


def generate(certificate, out):
    data = json.loads(certificate.read_text())
    profiles = {tuple(r['profile']): r['tree'] for r in data['profiles']}
    assert data['length'] == LENGTH and len(data['profiles']) == len(profiles) == 15
    assert set(profiles) == set(product([0], range(3), range(5)))
    leaves, branches = [], []
    for residues, tree in sorted(profiles.items()):
        visit(tree, list(zip(PRIMES[:3], residues, strict=True)), leaves, branches)
    for b in range(3):
        branches.append(branch([(2, 0), (3, b)], 5))
    branches.append(branch([(2, 0)], 3))
    assert len(leaves) == 233
    out.mkdir(parents=True, exist_ok=True)
    imports = ['Reflection61', 'Init.Data.Fin.Lemmas']
    for i in range(0, len(leaves), LEAVES_PER_MODULE):
        stem = f'Leaves61_{i // LEAVES_PER_MODULE:02}'
        module(out, stem, ['WeightedLeaf61Core'], leaves[i:i + LEAVES_PER_MODULE])
        imports.append(stem)
    branches.append('theorem no_cover_from_primes : ¬ ∃ a : Nat → Nat, CoversFromPrimes a :=\n'
                    '  no_cover_of_even_profile blocked_p2r0')
    module(out, 'Cases61', imports, branches)
    with (out / 'Cases61.lean').open('a') as output:
        output.write(f'\n#print axioms {NAMESPACE}.no_cover_from_primes\n')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('certificate', type=Path)
    parser.add_argument('out', type=Path)
    args = parser.parse_args()
    generate(args.certificate, args.out)
