"""Exact checks for the single-first-derivative part of the sixth obstruction.

The quartic symbol routine is shared with the independently derived first
prolongation. Entries of all matrices and tensors in this script are rational.
"""
from itertools import product
from pathlib import Path
import runpy

import sympy as sp

from midpoint_jets import H, Q, coefficients, dual_coefficient, weight

symbols = runpy.run_path(str(Path(__file__).resolve().parent.parent / 'affine' / 'ternary-prolongation.py'))
cubics = symbols['cubics']
symbol = symbols['symbol']
tensor_index = symbols['I']
derivative_pairs = symbols['dirs']

sixth = dual_coefficient(coefficients(), 6)
linear_part = {
    tree: int(23040 * value)
    for tree, value in sixth.items()
    if weight(tree) == (0, 0, 0, 1)
}


def tensor_eigenvector_coefficient():
    """For q=h and L_h R=-R/2 every one-B tree is a scalar times R."""
    def evaluate(tree):
        if tree == H:
            return 0, Q(1)
        directions, arguments = tree
        derivative_nodes = len(directions)
        value = Q(1)
        for child in directions + arguments:
            nodes, coefficient = evaluate(child)
            derivative_nodes += nodes
            value *= coefficient
        assert derivative_nodes <= 1
        if not directions and derivative_nodes:
            value *= -Q(1, 2)
        return derivative_nodes, value

    return sum(value * evaluate(tree)[1] for tree, value in linear_part.items())


def evaluate_linear_part(cubic, first_derivative, direction):
    def product_of(c, u, v):
        return tuple(
            sum(c[tensor_index((i, j, k))] * u[j] * v[k] for j, k in product(range(3), repeat=2))
            for i in range(3)
        )

    cache = {H: tuple(direction)}

    def evaluate(tree):
        if tree not in cache:
            directions, arguments = tree
            if directions:
                v = evaluate(directions[0])
                current = [sum(v[k] * first_derivative[10 * k + m] for k in range(3)) for m in range(10)]
            else:
                current = cubic
            cache[tree] = product_of(current, evaluate(arguments[0]), evaluate(arguments[1]))
        return cache[tree]

    return [sum(value * evaluate(tree)[i] for tree, value in linear_part.items()) for i in range(3)]


def symbol_ranks(cubic):
    s = symbol(tuple(cubic))
    basis = s.nullspace()
    # The 28 simplex lattice nodes are unisolvent for bivariate degree <= 6.
    nodes = [(1, i, j) for i in range(7) for j in range(7 - i)]
    columns = []
    for vector in basis:
        divisor = sp.gcd_list(list(vector))
        integral = [int(value / divisor) for value in vector]
        columns.append([value for h in nodes for value in evaluate_linear_part(cubic, integral, h)])
    first_prolongation = sp.zeros(3 * s.rows, len(derivative_pairs) * 10)
    for x, d in product(range(3), repeat=2):
        j = derivative_pairs.index(tuple(sorted([x, d])))
        first_prolongation[x*s.rows:(x+1)*s.rows, j*10:(j+1)*10] = s[:, d*10:(d+1)*10]
    return len(basis), sp.Matrix(columns).rank(), len(first_prolongation.to_DM().rref()[1])


if __name__ == '__main__':
    coefficient = tensor_eigenvector_coefficient()
    assert coefficient == 1
    print('T_C(B)(h) coefficient of lambda^3 R at q=lambda*h:', coefficient)
    print('cubic, dim ker S, rank T on ker S, rank of first prolongation (/60)')
    seeds = {
        'trace-axis': {(0, 0, 0): 3, (0, 1, 1): 1, (0, 2, 2): 1},
        'xy²−xz²': {(0, 1, 1): 1, (0, 2, 2): -1},
        'xy²+xz²': {(0, 1, 1): 1, (0, 2, 2): 1},
        'rank-one': {(0, 0, 0): 1},
        'diagonal rank-two': {(0, 0, 0): 1, (1, 1, 1): 1},
        'xyz': {(0, 1, 2): 1},
    }
    for name, entries in seeds.items():
        cubic = [entries.get(triple, 0) for triple in cubics]
        print(name, *symbol_ranks(cubic), flush=True)
