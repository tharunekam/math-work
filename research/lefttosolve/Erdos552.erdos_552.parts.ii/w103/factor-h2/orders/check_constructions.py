"""Exhaustive vertex, degree and common-neighbor checks on explicit finite examples."""
import hashlib
import json
from itertools import combinations_with_replacement
from math import isqrt
from pathlib import Path


def prime(n):
    return n >= 2 and all(n % j for j in range(2, isqrt(n) + 1))


def ruler(k):
    p = next(j for j in range(max(3, k), 2*k) if prime(j))
    marks = [2*p*i + i*i % p for i in range(k)]
    sums = [a+b for a,b in combinations_with_replacement(marks, 2)]
    assert len(set(sums)) == len(sums) and max(marks) <= 2*p*k
    return p, marks


def bipartite(marks, m):
    assert 2 * max(marks) < m
    return ([[(u+d) % m + m for d in marks] for u in range(m)] +
            [[(v-d) % m for d in marks] for v in range(m)])


def binary_field(q):
    def mul(x, y, polynomial):
        product = 0
        while y:
            if y & 1:
                product ^= x
            y >>= 1
            x <<= 1
            if x & q:
                x ^= polynomial
        return product

    for poly in range(q+1, 2*q, 2):
        table = [[mul(i,j,poly) for j in range(q)] for i in range(q)]
        if all(len(set(row)) == q for row in table[1:]):
            return table, poly
    raise ValueError(q)


def odd_graph(k):
    q = 1 << (k-1).bit_length()
    times, poly = binary_field(q)
    rays = [(0,1)] + [(1,s) for s in range(k)]
    vectors = [(times[t][x], times[t][y]) for x,y in rays for t in range(1,q)]
    assert len(vectors) == len(set(vectors)) == (k+1)*(q-1)
    graph = [[j for j,(x,y) in enumerate(vectors) if (times[a][y] ^ times[b][x]) == 1]
             for a,b in vectors]
    return graph, q, poly


def inspect(graph, k):
    paths = 0
    for u, adjacent in enumerate(graph):
        assert len(adjacent) == len(set(adjacent)) == k and u not in adjacent
        endpoints = set()
        for v in adjacent:
            assert u in graph[v]
            for x in graph[v]:
                if x != u:
                    assert x not in endpoints, (u, x)
                    endpoints.add(x)
        paths += len(endpoints)
    assert paths == len(graph)*k*(k-1)
    return {"vertices":len(graph), "edges":len(graph)*k//2, "two_step_paths":paths}


def main():
    rows = []
    for k in (2,4,6,8,10,12,16):
        p, marks = ruler(k)
        odd, q, poly = odd_graph(k)
        odd_result = inspect(odd,k)
        threshold = 18*k*k+2*k
        graphs = []
        for n in (threshold, threshold+1):
            anchor = odd if n % 2 else []
            size = len(anchor)
            assert size % 2 == n % 2
            even = bipartite(marks,(n-size)//2)
            graph = anchor + [[v+size for v in adjacent] for adjacent in even]
            assert len(graph) == n
            graphs.append(inspect(graph,k))
        rows.append({"degree":k,"prime":p,"field":q,"polynomial_bits":poly,"marks":marks,
                     "odd_anchor":odd_result,"threshold_graphs":graphs})
    path = Path(__file__).resolve()
    output = {"generator_sha256":hashlib.sha256(path.read_bytes()).hexdigest(),"examples":rows}
    print(json.dumps(output,indent=2))


if __name__ == "__main__":
    main()
