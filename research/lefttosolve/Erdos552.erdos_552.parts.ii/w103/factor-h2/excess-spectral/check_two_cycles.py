"""Check the only arithmetically possible two-cycle leaves at excess two.

The larger diagonal block is reconstructed from two rows by the cycle
commutation recurrence. The cross block is allowed any permutation of
the residue classes, and the small internal circulant has its exact degree.
"""
from itertools import combinations, permutations
import json

def diagonal_blocks(n):
    rows = [tuple(int(j in choices) for j in range(n))
            for choices in combinations(range(n), 3)]
    for first in rows:
        if first[0]:
            continue
        for second in rows:
            if second[1] or first[1] != second[0]:
                continue
            B = [first, second]
            for i in range(1, n+1):
                current, prev = B[-1], B[-2]
                row = tuple(current[(j-1)%n]+current[(j+1)%n]-prev[j] for j in range(n))
                if i+1<n:
                    if (any(x not in (0,1) for x in row) or row[i+1] or
                            any(row[j]!=B[j][i+1] for j in range(i+1))):
                        break
                elif row != B[(i+1)%n]:
                    break
                B.append(row)
            else:
                yield B[:n]

def run(a,b):
    blocks = seen = matches = 0
    n = a+b
    required = {(i,j) for start,w in ((0,a),(a,b)) for t in range(w)
                for i,j in [tuple(sorted((start+t,start+(t+1)%w)))]}
    for block in diagonal_blocks(b):
        blocks += 1
        for perm in permutations(range(a)):
            for step in ([0] if a==3 else [1,2]):
                seen += 1
                nbr = [set() for _ in range(n)]
                for j in range(b):
                    v = a+j
                    nbr[v]={a+k for k in range(b) if block[j][k]}
                    i=perm[j%a];nbr[v].add(i);nbr[i].add(v)
                if step:
                    for i in range(a):
                        nbr[i].update(((i+step)%a,(i-step)%a))
                if not all(len(s)==4 for s in nbr):
                    raise AssertionError()
                if all(len(nbr[i]&nbr[j])==int((i,j) not in required)
                       for i,j in combinations(range(n),2)):
                    matches += 1
    return dict(lengths=[a,b],cubic_diagonal_blocks=blocks,graphs=seen,realizations=matches)
if __name__=='__main__':
    print(json.dumps([run(3,12),run(5,10)],indent=2))
