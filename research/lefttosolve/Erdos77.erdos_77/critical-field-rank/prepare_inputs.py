"""Stage three hash-checked prior proofs with the public interfaces used by Lean 4.33.1."""
from pathlib import Path
import argparse
import hashlib


def checked(path, digest):
    data = path.read_bytes()
    if hashlib.sha256(data).hexdigest() != digest:
        raise ValueError(f'Unexpected source bytes at {path}')
    return data.decode()


def write_checked(path, text, digest):
    data = text.encode()
    if hashlib.sha256(data).hexdigest() != digest:
        raise ValueError(f'Unexpected projected source for {path.name}')
    path.write_bytes(data)


def prepare(external, prior, stage):
    work = prior / 'research/lefttosolve/Erdos77.erdos_77'
    source = checked(external / 'ProbMethodCombinatorics/Ramsey.lean',
        '1f8a9fc49f7d597c52ecdadfb27a67c4fb822468a71ac851c99b988f33162777')
    old = 'theorem exists_coloring_no_isMonochromatic (n k : ℕ) (hk : 2 ≤ k)'
    if source.count(old) != 1:
        raise ValueError('Unexpected first-moment declaration')
    source = source.replace(old, old.replace('(hk', '(_hk'))
    if hashlib.sha256(source.encode()).hexdigest() != '5d4a796fc13571b18049c8c55d3ceba67f9e67cd007e3a1e055ae63a9dc26fd0':
        raise ValueError('Unexpected historical 4.33.1 binder port')
    source = source.split('/-- **Erdős–Szekeres**')[0]
    source = source.replace('import ', 'public import ', 5)
    source = source.replace('namespace ProbMethodCombinatorics',
        '@[expose] public section\n\nnamespace ProbMethodCombinatorics', 1)
    start = source.rfind('/--', 0, source.index('def RamseyProperty'))
    end = source.index('/-- **Erdős 1947**')
    source = source[:start] + source[end:]
    source = source.replace('public import Mathlib.Order.Lattice.Nat', 'public import Mathlib.Data.Finset.Powerset')
    source = source.replace('public import Mathlib.Data.Fintype.Perm', 'public import Mathlib.Data.Fintype.Card')
    source = 'module\n' + source + '\nend ProbMethodCombinatorics\n\n#print axioms ProbMethodCombinatorics.exists_coloring_no_isMonochromatic\n'
    write_checked(stage/'ErdosFirstMomentExternal.lean', source,
        '62d47ef4462c272f110203ad17748d505e4c964a295375fd889d7209330d7f80')

    source = checked(work/'RamseyBounds.Checkpoint3.lean',
        '355fa2e3893b64436b071f82b222f5b50ab000afcf47703f6ed3fbc2894353f1')
    source = source[source.index('namespace Erdos77Bounds'):source.index('/-- The exact normalized sequence')]
    source = source.replace('lt_of_lt_of_le (by positivity) hs', 'lt_of_lt_of_le (Nat.pow_pos (by decide : 0<2)) hs')
    source = ('module\npublic import Mathlib.Combinatorics.SimpleGraph.Clique\n'
        'public import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Ramsey\n\n'
        '@[expose] public section\n\n' + source + '\nend Erdos77Bounds\n\n'
        '#print axioms Erdos77Bounds.clique_or_compl_of_classicalRamsey_le_card\n'
        '#print axioms Erdos77Bounds.exists_critical_graph\n')
    write_checked(stage/'RamseyBounds.lean', source,
        'beb04d26f12d52b71011fb2cddabbbf39455b17f9a4d90e7c94bf3fc1a3e5fb8')

    source = checked(work/'checkpoints/binary_local/ErdosFirstMomentFinite.lean',
        '3a7ee413fe8f37c76dccb3764710ee7681f5963c36ac146097c8cb1f3a3095d3')
    source = source.split('/-- Uniform integer form')[0].replace('import ', 'public import ', 4)
    source = source.replace('public import Mathlib.Tactic.Ring\n','').replace('public import Mathlib.Data.Nat.Choose.Bounds\n','')
    source = source.replace('namespace Erdos77FirstMoment','@[expose] public section\n\nnamespace Erdos77FirstMoment',1)
    source = 'module\n'+source+'\nend Erdos77FirstMoment\n\n#print axioms Erdos77FirstMoment.classical_first_moment\n'
    write_checked(stage/'ErdosFirstMomentFinite.lean', source,
        '540b8da454bc0817ec997bee6037937203518999465aed9dd26cfc8734b4ab7e')


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('external', type=Path)
    parser.add_argument('prior', type=Path)
    parser.add_argument('stage', type=Path)
    args = parser.parse_args()
    args.stage.mkdir(parents=True, exist_ok=True)
    prepare(args.external, args.prior, args.stage)
