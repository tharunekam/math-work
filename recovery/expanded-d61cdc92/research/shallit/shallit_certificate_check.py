#!/usr/bin/env python3
"""Exact, candidate-only checker for Shallit's shifted Hankel problem.

Not a search, Lean proof, or official checker receipt. Supply an explicit
zero-based shift k, positive order n, and optionally a proposed integer
right-kernel vector. The determinant is computed independently over Z.
"""
import argparse
import json
from functools import lru_cache

MORPHISM = {1: (1, 2), 2: (2, 3), 3: (1, 4), 4: (3, 2)}

@lru_cache(maxsize=None)
def term(k):
    if k < 0:
        raise ValueError('negative index')
    state = 1
    for bit in bin(k)[2:]:
        state = MORPHISM[state][int(bit)]
    return state


def det_bareiss(matrix):
    a = [row[:] for row in matrix]
    n = len(a)
    assert n and all(len(row) == n for row in a)
    sign, prev = 1, 1
    for p in range(n - 1):
        if a[p][p] == 0:
            q = next((q for q in range(p+1,n) if a[q][p] != 0), None)
            if q is None:
                return 0
            a[p], a[q] = a[q], a[p]
            sign = -sign
        pivot = a[p][p]
        for i in range(p+1,n):
            for j in range(p+1,n):
                num = a[i][j]*pivot - a[i][p]*a[p][j]
                v, rem = divmod(num,prev)
                if rem:
                    raise ArithmeticError('nonexact Bareiss division')
                a[i][j] = v
            a[i][p] = 0
        prev = pivot
    return sign*a[-1][-1]


def check(k, n, vector=None):
    if k < 0 or n < 1:
        raise ValueError('require k >= 0 and n >= 1')
    segment = [term(k+i) for i in range(2*n-1)]
    matrix = [segment[i:i+n] for i in range(n)]
    determinant = det_bareiss(matrix)
    result = {'shift_zero_based': k, 'order': n, 'segment': segment,
              'determinant': determinant, 'singular': determinant == 0}
    if vector is not None:
        if len(vector) != n or not any(vector):
            raise ValueError('kernel vector must have length n and be nonzero')
        products = [sum(x*y for x,y in zip(row,vector)) for row in matrix]
        result.update(kernel_vector=vector, matrix_times_vector=products,
                      kernel_certificate_valid=not any(products))
        if not any(products) and determinant != 0:
            raise ArithmeticError('inconsistent checks')
    return result


def selftest():
    from itertools import permutations, product
    word = [1]
    for _ in range(10):
        word = [c for a in word for c in MORPHISM[a]]
    assert [term(i) for i in range(len(word))] == word
    def leibniz(a):
        n = len(a)
        out = 0
        for p in permutations(range(n)):
            v = (-1)**sum(p[i] > p[j] for i in range(n) for j in range(i+1,n))
            for i in range(n):
                v *= a[i][p[i]]
            out += v
        return out
    for n in (1,2,3):
        for entries in product((-1,0,1), repeat=n*n):
            a = [list(entries[i*n:(i+1)*n]) for i in range(n)]
            assert det_bareiss(a) == leibniz(a)
    assert check(0,2,[1,1])['kernel_certificate_valid'] is False
    print('PASS: 1024 morphism terms; 19,767 small integer matrices; false kernel witness rejected')

if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--selftest', action='store_true')
    parser.add_argument('k', nargs='?', type=int)
    parser.add_argument('n', nargs='?', type=int)
    parser.add_argument('--vector', nargs='+', type=int)
    args = parser.parse_args()
    if args.selftest:
        selftest()
    else:
        if args.k is None or args.n is None:
            parser.error('supply k and n or --selftest')
        print(json.dumps(check(args.k,args.n,args.vector),indent=2))
