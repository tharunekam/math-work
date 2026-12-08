"""Enumerate every prime path up to a stated terminal bound using only integer arithmetic."""
import json
from math import isqrt, prod


def prime_table(bound):
    prime = [True] * (bound + 1)
    prime[0] = prime[1] = False
    for d in range(2, isqrt(bound) + 1):
        if prime[d]:
            for multiple in range(d*d, bound+1, d):
                prime[multiple] = False
    return prime


def prime_paths(start, prime):
    if start >= len(prime) or not prime[start]:
        return
    stack = [([start], [], start+1, start)]
    while stack:
        vertices, factors, numerator, denominator = stack.pop()
        yield vertices, factors, numerator, denominator
        p = vertices[-1]
        for m in range(2, len(prime)//p+1, 2):
            child = m*p-1
            if prime[child]:
                stack.append((vertices+[child], factors+[m], numerator*(child+1), denominator*child))


def check():
    limit = 32767
    primes = prime_table(limit)
    hits = []
    checked = 0
    for L in range(1, 15):
        X = 2**L
        targets = [(q,X**q+1,(X+1)*X**(q-1)) for q in range(2, 33)]
        for vertices, factors, numerator, denominator in prime_paths(2*X-1,primes):
            checked += 1
            assert numerator*vertices[-1] == denominator*(vertices[0]+1)*prod(factors)
            for q, c, d in targets:
                if numerator*c == denominator*d:
                    hits.append(dict(L=L,q=q,vertices=vertices,factors=factors))
    hits.sort(key=lambda r:(r['L'],r['q']))
    assert [(r['L'],r['q'],r['vertices']) for r in hits] == [
        (1,3,[3]),(1,4,[3,17]),(1,5,[3,11]),(1,7,[3,11,43]),
        (1,8,[3,11,43,257]),(2,3,[7,13])]
    constructions = 0
    for L in range(1,17):
        X = 2**L
        for n in range(17):
            q = 2*n+3
            factors = [2]*(L-1) + ([2*X]+[2]*(L-1))*n
            vertices = [2*X-1]
            for m in factors:
                vertices.append(m*vertices[-1]-1)
            assert (X+1)*vertices[-1] == X**q+1 and 2*prod(factors) == X**(q-2)
            for parent, child in zip(vertices,vertices[1:]):
                w = child+1
                assert w//(w & -w) == parent
            constructions += 1
    weak = [3,11,43,171,683]
    assert all(b == 4*a-1 for a,b in zip(weak,weak[1:]))
    assert primes[weak[-1]] and not primes[171]
    assert prod(v+1 for v in weak)*683 == prod(weak)*1024
    return dict(max_vertex=limit, L_inclusive=[1,14], q_inclusive=[2,32],
                prime_paths_checked=checked, target_equalities_checked=31*checked,
                matches=hits, odd_constructions=constructions,
                prime_terminal_with_composite_interior={'L':1,'q':11,'vertices':weak})


if __name__ == '__main__':
    print(json.dumps(check(), indent=2))
