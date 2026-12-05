"""Reconstruct Jones's five signed time-polynomial tables by integration."""
import argparse
import hashlib
from pathlib import Path
import re

MODULE = 'EuclideanMidpointRigidity'
PATH_DEF = re.compile(r'private def path([2-6]) \(negative : Bool\) : TimePolynomial :=\n.*?(?=\n\n)',re.S)
INTEGRAL = re.compile(r'(private theorem integrate([2-6]) \(negative : Bool\) : '
    r'dirichlet \(force\2 negative\) = path\2 negative :=) by\n  cases negative <;> decide \+kernel')


def generate(modules, out):
    out.mkdir(parents=True, exist_ok=True)
    trees = (modules/'JetTrees.lean').read_text()
    original = (modules/'DirichletTables.lean').read_text()
    for content, digest in [(trees,'989980140f49fcf0d14eb8578cbecb7d330fc59acce707831523a508a17d7363'),
                            (original,'114669a49a89cc3d3de49ac6a5bb863806cbe56995e54763bce1357749fd02e8')]:
        if hashlib.sha256(content.encode()).hexdigest() != digest:
            raise ValueError('Unexpected Dirichlet table or tree arithmetic source')
    definitions = trees[trees.index('inductive Tree where'):trees.index('section Evaluation')]
    data = original[original.index('private def withSign'):original.index('private def paths ')]
    fixture = ['import Init.Data.Rat.Lemmas', 'noncomputable section',
               'local notation "ℕ" => Nat', 'local notation "ℚ" => Rat',
               'set_option maxHeartbeats 100000000', 'set_option maxRecDepth 100000',
               'namespace EuclideanMidpointRigidity.Jet',definitions,
               'namespace DirichletTables', 'open Tree (direction)',data]
    for n in range(2,7):
        fixture.extend([f'theorem signed_integral_{n} (negative : Bool) : '
                        f'dirichlet (force{n} negative) = path{n} negative := by\n'
                        '  cases negative <;> decide +kernel',
                        f'#print axioms signed_integral_{n}'])
    fixture.extend(['end DirichletTables','end EuclideanMidpointRigidity.Jet'])
    (out/'SignedIntegrals.lean').write_text('\n\n'.join(fixture)+'\n')
    packed,count = PATH_DEF.subn(lambda m:
        f'private def path{m[1]} (negative : Bool) : TimePolynomial := dirichlet (force{m[1]} negative)',original)
    packed, lemmas = INTEGRAL.subn(r'\1 rfl',packed)
    if count!=5 or lemmas!=5:
        raise ValueError(f'Unexpected input tables and integration lemmas: {count}, {lemmas}')
    (out/'DirichletTables.lean').write_text(packed)
    print('source',len(original.encode()),'reconstructed',len(packed.encode()),
          'sha256',hashlib.sha256(packed.encode()).hexdigest())


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('modules',type=Path)
    parser.add_argument('out',type=Path)
    args=parser.parse_args()
    generate(args.modules,args.out)
