"""Generate the three proof trees and a single immutable list of kernel checks."""
import importlib.util
import json
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
WORKER = HERE.parent.parent
FINITE = WORKER / 'finite-next'


def import_exporter():
    spec = importlib.util.spec_from_file_location('weighted_leaf_export', WORKER / 'exact61' / 'export_lean.py')
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def add_tree(out, name, source, excluded):
    primes, length = source['primes'], source['length']
    leaf = import_exporter()
    leaf.NAMESPACE = 'Fleet687.' + name
    leaf.PRIMES, leaf.LENGTH = tuple(primes), length
    core = 'Restricted73Core' if excluded else 'WeightedCover'
    kernel = 'Fleet687.Restricted73' if excluded else 'Fleet687.Weighted'
    spec = name + 'Spec'
    declarations = [
        f'def primes : List Nat := {primes}',
        f'def spec : {kernel}.Spec := ⟨primes, {length}, {max(primes).bit_length()}⟩',
        f'abbrev Profile := {kernel}.Profile',
        f'abbrev CoversFromPrimes := {kernel}.CoversFromPrimes spec',
        f'abbrev BlockedFromPrimes := {kernel}.BlockedFromPrimes spec',
        f'abbrev BucketOK := {kernel}.BucketOK spec',
        f'abbrev blockedFromPrimes_of_all_residues := @{kernel}.blockedFromPrimes_of_all_residues spec',
        f'abbrev blockedFromPrimes_of_leaf := @{kernel}.blockedFromPrimes_of_leaf spec',
        f'abbrev leafOK_of_bucketOK := @{kernel}.leafOK_of_bucketOK spec',
    ]
    leaf.module(out, spec, [core], declarations)
    if excluded:
        ordinary_leaf = leaf.leaf
        forbidden = set(map(tuple, source['excluded_residues']))
        leaf.leaf = lambda fixed, sites: ordinary_leaf(fixed, sites, excluded=forbidden)

    leaves, joins = [], []
    for profile in sorted(source['profiles'], key=lambda v: v['profile']):
        fixed = list(zip(primes[:3], profile['profile'], strict=True))
        leaf.visit(profile['tree'], fixed, leaves, joins)
    for parity in [0,1]:
        for residue in range(3):
            joins.append(leaf.branch([(2,parity), (3,residue)], 5))
        joins.append(leaf.branch([(2,parity)], 3))
    joins.append(leaf.branch([], 2))
    if excluded:
        conclusion = """theorem no_cover_from_primes :
    ¬ ∃ a : Nat → Nat, Fleet687.Restricted73.Admissible a ∧ CoversFromPrimes a := by
  rintro ⟨a, admitted, covered⟩
  exact blocked_ a (by intro z hz; simp at hz) admitted covered"""
    else:
        conclusion = """theorem no_cover_from_primes : ¬ ∃ a : Nat → Nat, CoversFromPrimes a := by
  rintro ⟨a, covered⟩
  exact blocked_ a (by intro z hz; simp at hz) covered"""
    join_module = name + 'Cases'
    joins.extend([conclusion, '#print axioms no_cover_from_primes'])
    members = []
    for i in range(0, len(leaves), leaf.LEAVES_PER_MODULE):
        stem = f'{name}Leaves{i // leaf.LEAVES_PER_MODULE:02}'
        leaf.module(out, stem, [spec], leaves[i:i+leaf.LEAVES_PER_MODULE])
        members.append(stem)
    leaf.module(out, join_module, [spec, 'Init.Data.Fin.Lemmas', *members], joins)
    return [spec, *members, join_module]


def main(out):
    out.mkdir(parents=True, exist_ok=True)
    def load(name):
        return json.loads((HERE / name).read_text())
    table = load('examples.json')
    evidence = load('validation.json')
    upper = load('upper.json')
    with TemporaryDirectory() as tmp:
        tmp = Path(tmp)
        upper['cutoff'] = 73
        (tmp / 'input.json').write_text(json.dumps(upper))
        row = table['examples'][0]
        receipt = {'cutoff': 73, 'Y': 189, 'primes': table['primes'], 'residues': row['residues'],
                   'primorial': table['period'], 'consecutive_units': [row['first_unit']],
                   'proof': {'leaves': evidence['certificates']['upper']['leaves']}}
        (tmp / 'receipt.json').write_text(json.dumps(receipt))
        subprocess.run([sys.executable, '-I', str(FINITE / 'export.py'), str(tmp / 'input.json'),
                        str(tmp / 'receipt.json'), str(out)], check=True)
    subprocess.run(['patch', '--batch', '--fuzz=0', '--output', str(out / 'Restricted73Core.lean'),
                    str(out / 'WeightedCover.lean'), str(HERE / 'restricted-kernel.patch')], check=True)
    modules = (out / 'modules.txt').read_text().splitlines()
    modules.append('Restricted73Core')
    modules.extend(add_tree(out, 'Joker73', load('one-survivor.json'), False))
    modules.extend(add_tree(out, 'Shape73', load('shape.json'), True))
    for name in ['Tail73', 'ForcedPair73', 'ReciprocalBarrier']:
        source = HERE.parent / (name + '.lean') if name == 'ReciprocalBarrier' else HERE / (name + '.lean')
        shutil.copyfile(source, out / (name + '.lean'))
        modules.append(name)
    assert len(set(modules)) == len(modules)
    (out / 'modules.txt').write_text('\n'.join(modules) + '\n')
    groups = {
        'WeightedCover': ('Weighted', ['leafOK_of_bucketOK','blockedFromPrimes_of_leaf','blockedFromPrimes_of_all_residues']),
        'Restricted73Core': ('Restricted73', ['leafOK_of_bucketOK','blockedFromPrimes_of_leaf','blockedFromPrimes_of_all_residues']),
        'Witness73': ('Exact73', ['integer_cover','translated_residues','period_eq_prime_product','consecutive_units']),
        'Reflection73': ('Exact73', ['coversFromPrimes_flip','no_cover_of_even_profile']),
        'Cases73': ('Exact73', ['no_cover_from_primes']),
        'Exact73': ('Exact73', ['cover_lower','not_cover_upper','cover_iff','exact_on_interval']),
        'Joker73Cases': ('Joker73', ['no_cover_from_primes']),
        'Shape73Cases': ('Shape73', ['no_cover_from_primes']),
        'Tail73': ('ForcedPair73', ['exact_pair_of_obstruction','concrete_old_pair','primorial_eq','concrete_gap']),
        'ForcedPair73': ('ForcedPair73', ['two_required','required_final_residue','extremal_pairs']),
        'ReciprocalBarrier': ('ReciprocalBarrier', ['no_strict_leaf']),
    }
    audit = {module: ['Fleet687.' + namespace + '.' + name for name in names]
             for module, (namespace, names) in groups.items()}
    (out / 'audit.json').write_text(json.dumps(audit, indent=2) + '\n')


if __name__ == '__main__':
    main(Path(sys.argv[1]).resolve())
