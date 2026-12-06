"""Build the single-file proof from its checked component sources."""
import argparse
import hashlib
import re
from pathlib import Path

TARGET = 'opg-exact-colorings-of-graphs.R2.H1.R1.H1'
PARENT = 'OMAReductions.R_opg_exact_colorings_of_graphs_R2_H1_R1'
ATTRIBUTION = """-- Credit: @tharunekam

/-!
Erickson's three boundary lines for the palette sizes of infinite complete graphs.

The parent reduction and the marked-bipartite necessary condition are due to
@i-qedaudit. @ordinarybob previously checked all finite pairs with c ≤ 512.
Stacey and Weidl and Ranđelović established asymptotic results for this problem.
The rainbow bipartition with marker colors follows Ranđelović's approach.
We implement the forced markers using the classical cyclic Latin squares of
odd order and use a short prime sieve to obtain effective bounds and complete
the remaining finite color palettes in Lean.
-/"""

def assemble(worker: Path, destination: Path, packed: bool = False, tight: bool = False) -> dict:
    files = {}
    for path in worker.rglob('*.lean'):
        if {'proofs', 'portable'}.intersection(path.relative_to(worker).parts):
            continue
        if path.stem in files:
            raise ValueError(f'duplicate module {path.stem}')
        files[path.stem] = path
    if tight:
        for name in ('FiniteTriangle', 'FiniteIntegration', 'SieveParameters', 'BoundaryMain'):
            files[name] = files['Tight'+name]
    if packed:
        files['FiniteTriangle'] = files['PackedFiniteTriangle']
    sections = []
    visited = set()
    def append(name):
        if name in visited:
            return
        visited.add(name)
        lines = files[name].read_text().splitlines()
        for line in lines:
            if line.startswith('import '):
                dependency = line.removeprefix('import ').strip()
                if dependency in files:
                    append(dependency)
                elif not (dependency == PARENT or dependency in ('Aesop', 'Init') or
                          dependency.startswith(('Init.', 'Mathlib.')) or dependency == 'Mathlib'):
                    raise ValueError(f'{name} has unexpected dependency {dependency}')
        body = '\n'.join(line for line in lines if line != 'prelude' and not
                         line.startswith(('import ', '#print '))).strip()
        sections.append(body)
    append('BoundaryMain')
    proof = '\n\n'.join([f'import {PARENT}', ATTRIBUTION, *sections]) + '\n'
    if len(re.findall(r'(?m)^theorem OMA\.solution\s*:', proof)) != 1:
        raise ValueError('single public solution declaration missing')
    destination.parent.mkdir(parents=True, exist_ok=True)
    destination.write_text(proof)
    return {'modules': len(visited), 'bytes': len(proof.encode()), 'sha256': hashlib.sha256(proof.encode()).hexdigest()}

if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('worker', type=Path)
    parser.add_argument('destination', type=Path)
    variant = parser.add_mutually_exclusive_group()
    variant.add_argument('--packed', action='store_true')
    variant.add_argument('--tight', action='store_true')
    args = parser.parse_args()
    print(assemble(args.worker, args.destination, args.packed, args.tight))
