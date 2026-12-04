#!/usr/bin/env python3
"""Exact positive, distinct cube-square verification; creates Lean only on success.

Input JSON: {"kind":"additive_roots"|"semimagic_roots", "roots":[[...]*3]*3}
Every root must be a positive integer or an exact rational string such as "7/3".
No floating-point input is accepted. Ordinary arithmetic success is NOT Lean
acceptance. Run the generated exact target through the unchanged official checker.
"""
import argparse
import hashlib
import json
from fractions import Fraction
from functools import reduce
from math import lcm
from pathlib import Path
import sys

sys.set_int_max_str_digits(0)
TARGET = 'MagicSquares.exists_semi_magic_square_cubes'


def exact_root(value):
    if isinstance(value, bool) or not isinstance(value, (str, int)):
        raise ValueError('Roots must be integers or exact rational strings, never floats.')
    return Fraction(value)


def verify(data):
    raw = data['roots']
    if not isinstance(raw, list) or len(raw) != 3 or any(not isinstance(row, list) or len(row) != 3 for row in raw):
        raise ValueError('Expected exactly three rows of three roots.')
    roots = [[exact_root(x) for x in row] for row in raw]
    flat = [x for row in roots for x in row]
    if not all(x > 0 for x in flat):
        raise ValueError('Every root must be strictly positive.')
    if len(set(flat)) != 9:
        raise ValueError('All nine roots must be globally distinct.')
    kind = data.get('kind')
    if kind == 'additive_roots':
        cubes = [[x**3 for x in row] for row in roots]
        if any(cubes[i][j] - cubes[i][0] - cubes[0][j] + cubes[0][0] != 0 for i in range(3) for j in range(3)):
            raise ValueError('The four additive identities do not all hold.')
        # Both coordinate maps are permutations in either row/column; determinant
        # 2-1 is nonzero modulo 3, so this also preserves all nine distinct cells.
        roots = [[roots[(i+j) % 3][(i+2*j) % 3] for j in range(3)] for i in range(3)]
    elif kind != 'semimagic_roots':
        raise ValueError('Unknown kind; explicitly choose additive_roots or semimagic_roots.')
    rational_cubes = [[x**3 for x in row] for row in roots]
    lines = [sum(row) for row in rational_cubes] + [sum(rational_cubes[i][j] for i in range(3)) for j in range(3)]
    if len(set(lines)) != 1:
        raise ValueError('The three row sums and three column sums do not all agree.')
    scale = reduce(lcm, (x.denominator for row in roots for x in row), 1)
    integer_roots = [[int(scale*x) for x in row] for row in roots]
    if any(Fraction(n, scale) != x for ns,xs in zip(integer_roots,roots) for n,x in zip(ns,xs)):
        raise ArithmeticError('Denominator clearing failed.')
    integer_cubes = [[x**3 for x in row] for row in integer_roots]
    integer_lines = [sum(row) for row in integer_cubes] + [sum(integer_cubes[i][j] for i in range(3)) for j in range(3)]
    if len(set(integer_lines)) != 1 or min(x for row in integer_roots for x in row) <= 0 or len(set(x for row in integer_roots for x in row)) != 9:
        raise ArithmeticError('Independent integer verification failed.')
    return {'target':TARGET, 'ordinary_exact_verification':True, 'lean_checked':False,
            'input_kind':kind, 'denominator_scale':str(scale),
            'integer_roots':[[str(x) for x in row] for row in integer_roots],
            'integer_cubes':[[str(x) for x in row] for row in integer_cubes],
            'common_sum':str(integer_lines[0]), 'six_equal_line_sums':[str(x) for x in integer_lines]}


def lean_source(result):
    rows = ['![' + ', '.join(row) + ']' for row in result['integer_roots']]
    matrix = '![' + ',\n      '.join(rows) + ']'
    return ('import FormalConjectures.Wikipedia.MagicSquares\n\n'
            '-- Exact full target; source still requires the unchanged official checker.\n'
            '-- Credit: @tharunekam\n'
            'theorem OMA.solution : type_of% @MagicSquares.exists_semi_magic_square_cubes := by\n'
            f'  let roots : Fin 3 → Fin 3 → ℕ := {matrix}\n'
            '  let m : Fin 3 → Fin 3 → ℕ := fun i j => roots i j ^ 3\n'
            '  have hpos : ∀ i j, 0 < roots i j := by decide\n'
            f'  refine ⟨m, {result["common_sum"]}, ?_, ?_, ?_, ?_⟩\n'
            '  · decide\n'
            '  · intro i j\n'
            '    exact ⟨roots i j, hpos i j, rfl⟩\n'
            '  · decide\n'
            '  · decide\n')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('input', type=Path)
    parser.add_argument('--out', type=Path, required=True)
    args = parser.parse_args()
    raw = args.input.read_bytes()
    result = verify(json.loads(raw))
    result['input_sha256'] = hashlib.sha256(raw).hexdigest()
    source = lean_source(result)
    result['unverified_lean_source_sha256'] = hashlib.sha256(source.encode()).hexdigest()
    # No partial output directory is created for an invalid candidate.
    args.out.mkdir(parents=True, exist_ok=False)
    (args.out/'ordinary-exact-verification.json').write_text(json.dumps(result, indent=2)+'\n')
    (args.out/(TARGET+'.lean')).write_text(source)
    print(json.dumps({'ordinary_exact_verification':True, 'lean_checked':False,
                      'target':TARGET, 'input_sha256':result['input_sha256'],
                      'max_root_digits':max(len(x) for row in result['integer_roots'] for x in row)}))


if __name__ == '__main__':
    main()
