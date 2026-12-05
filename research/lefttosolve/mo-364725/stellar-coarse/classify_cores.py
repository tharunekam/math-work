"""Independently classify first closed tetrahedral families from minimum_star.cpp.

For an eight-vertex presentation, the isomorphism signature is the minimum of
the sorted masks over every one of the 8! vertex permutations.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations
import json
import random
import sys


@lru_cache(None)
def maps(vertices):
    return [tuple(sum(1 << p[i] for i in range(vertices) if mask >> i & 1)
                  for mask in range(1 << vertices))
            for p in permutations(range(vertices))]


def signature(faces):
    n = max(t.bit_length() for t in faces)
    if n == 8:
        return min(tuple(sorted(table[t] for t in faces)) for table in maps(8))
    # The same refinement routine accepts any uniform simplex size.
    from minimum_star_links import canonical
    return canonical(tuple(tuple(i for i in range(n) if t >> i & 1) for t in faces))


def boundary_matrix(columns):
    rows = sorted({t ^ (1 << i) for t in columns for i in range(t.bit_length()) if t >> i & 1})
    positions = {r:i for i,r in enumerate(rows)}
    matrix = [[0]*len(columns) for r in rows]
    for j,t in enumerate(columns):
        for k,vertex in enumerate(i for i in range(t.bit_length()) if t >> i & 1):
            matrix[positions[t ^ (1 << vertex)]][j] = (-1)**k
    return rows,matrix


def echelon(matrix, order, prime):
    """Return selected independent rows and echelon pivots over a prime field."""
    pivots = {}
    selected = []
    for row in order:
        vector = [x % prime for x in matrix[row]]
        for i in range(len(vector)):
            if not vector[i]: continue
            if i not in pivots:
                multiplier = pow(vector[i], -1, prime)
                pivots[i] = [(x*multiplier) % prime for x in vector]
                selected.append(row)
                break
            factor = vector[i]
            vector = [(x-factor*y) % prime for x,y in zip(vector,pivots[i])]
    return selected,pivots


def determinant(matrix):
    """Bareiss elimination, including checks of each exact integer division."""
    a = [row[:] for row in matrix]
    sign = previous = 1
    for k in range(len(a)-1):
        pivot = next((i for i in range(k,len(a)) if a[i][k]),None)
        if pivot is None: return 0
        if pivot != k:
            a[pivot],a[k] = a[k],a[pivot]
            sign = -sign
        for i in range(k+1,len(a)):
            for j in range(k+1,len(a)):
                numerator = a[k][k]*a[i][j]-a[i][k]*a[k][j]
                assert numerator % previous == 0
                a[i][j] = numerator//previous
        previous = a[k][k]
    return sign*a[-1][-1]


def classify(columns):
    rows,matrix = boundary_matrix(columns)
    order = list(range(len(rows)))
    for prime in (2,3,5,7,11,13):
        selected,pivots = echelon(matrix,order,prime)
        if len(selected)==len(columns): continue
        free_column = next(i for i in range(len(columns)) if i not in pivots)
        witness = [int(i==free_column) for i in range(len(columns))]
        for i in sorted(pivots,reverse=True):
            witness[i] = -sum(x*y for x,y in zip(pivots[i][i+1:],witness[i+1:])) % prime
        assert any(witness) and all(sum(x*y for x,y in zip(r,witness)) % prime == 0 for r in matrix)
        return {"prime_divisor":prime,"rank":len(selected),"nullvector":witness}
    shuffle = random.Random(0)
    for trial in range(200):
        selected,_ = echelon(matrix,order,2)
        value = determinant([matrix[i] for i in selected])
        if abs(value)==1:
            return {"determinant":value,"selected_ridges":[rows[i] for i in selected]}
        shuffle.shuffle(order)
    return {"unresolved":True}


def main(paths):
    classes = Counter()
    for path in paths:
        for line in open(path):
            faces = tuple(int(x) for x in line.strip().removeprefix("core ").split(",") if x)
            classes[signature(faces)] += 1
    for faces,count in sorted(classes.items()):
        cert = classify(faces)
        cert.update(top_simplices=faces,presentations=count)
        print(json.dumps(cert,sort_keys=True))


if __name__ == "__main__":
    main(sys.argv[1:])
