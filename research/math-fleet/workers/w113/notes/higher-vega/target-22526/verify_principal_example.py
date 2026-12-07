from fractions import Fraction
from itertools import combinations
from pathlib import Path
import json
import sys

def adjacent(i, j):
    if i > j:
        return adjacent(j, i)
    if i == j:
        return False
    if j < 8:
        return 3 <= j - i <= 5
    if i < 8:
        return j < 14 and (j - 8) % 3 == i // 3
    if j < 14:
        return j - i in (1, 5)
    if i < 14:
        return (i - 8) % 2 == j - 14
    return (i, j) == (14, 15)

def solve(a):
    n = len(a)
    system = [[Fraction(x) for x in row] + [Fraction(-1)] for row in a]
    for k in range(n):
        pivot = next((j for j in range(k, n) if system[j][k]), None)
        if pivot is None:
            return None
        system[k], system[pivot] = system[pivot], system[k]
        p = system[k][k]
        system[k] = [v / p for v in system[k]]
        for j, row in enumerate(system):
            if j != k and row[k]:
                r = row[k]
                system[j] = [x - r * y for x, y in zip(row, system[k])]
    return [row[-1] for row in system]

def main():
    data = json.loads((Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).with_name('principal-copositivity-example.json')).read_text())
    sites = data['sites']
    assert sites == [v for v in range(16) if (22526 >> v) & 1]
    rays = data['rays']
    n = len(rays)
    sums = [sum(v) for v in rays]
    Q = [[0] * n for _ in range(n)]
    edges = [(i,j) for i,x in enumerate(sites) for j,y in enumerate(sites) if adjacent(x,y)]
    for item in data['portfolio']['terms']:
        z = int(item['weight'])
        assert z > 0
        Y = []
        for v, s, code in zip(rays, sums, item['endpoint'], strict=True):
            mask, pivot = divmod(code, 13)
            assert 0 <= mask < 1 << 12 and not (mask >> pivot & 1)
            y = [2*x*(mask >> j & 1) for j,x in enumerate(v)]
            if pivot < 12:
                y[pivot] = s - sum(y)
            assert sum(y) == s and all(0 <= u <= 2*x for u,x in zip(y,v))
            Y.append(y)
        for i in range(n):
            for j in range(n):
                energy = sum(Y[i][p]*Y[j][q] for p,q in edges)
                Q[i][j] += z * (4*sums[i]*sums[j] - 25*energy)
    assert Q == [[int(v) for v in row] for row in data['slack_decimal']]
    assert Q == list(map(list,zip(*Q))) and all(Q[i][i] >= 0 for i in range(n))
    active = [i for i in range(n) if min(Q[i]) < 0]
    screened = singular = nonsingular = 0
    for size in range(1,len(active)+1):
        for I in combinations(active,size):
            if any(all(Q[i][j] >= 0 for j in I) for i in I):
                screened += 1
                continue
            p = solve([[Q[i][j] for j in I] for i in I])
            if p is None:
                singular += 1
            else:
                nonsingular += 1
                assert min(p) <= 0
    stats = dict(coefficients=n*(n+1)//2,negative_offdiagonal=sum(Q[i][j]<0 for i in range(n) for j in range(i)),active_rows=len(active),principal_subsets_after_row_screen=singular+nonsingular,principal_subsets_row_screened=screened,physical_selector_tables=len(data['portfolio']['terms']))
    assert stats == data['expected']
    print(json.dumps(dict(**stats,singular=singular,nonsingular=nonsingular,copositive=True),sort_keys=True))

if __name__ == '__main__':
    main()
