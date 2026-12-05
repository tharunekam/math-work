"""Q-matrices and marked even/odd incidence matrices for a cyclic-22 design."""
from itertools import combinations_with_replacement,permutations,product
from collections import Counter
import json
def quotient_matrices():
    columns=[s for s in combinations_with_replacement(range(7),6) if sum(s)==12 and sum(x*x for x in s)==32]
    result=set()
    for a in columns:
        for prototype in columns:
            for b in set(permutations(prototype)):
                c=tuple(6-x-y for x,y in zip(a,b))
                if tuple(sorted(c)) not in columns:continue
                result.add(min(tuple(sorted(tuple(line[i] for i in perm) for line in zip(a,b,c))) for perm in permutations(range(3))))
    return sorted(result)
def parity(m):
    columns=[]
    for a in zip(*m):
        options=[b for b in product(*(range(-x,x+1,2) for x in a)) if sum(x*x for x in b)==12]
        columns.append(options)
    def dot(a,b):return sum(x*y for x,y in zip(a,b))
    count=0;rows=set()
    for a in columns[0]:
        for b in columns[1]:
            if dot(a,b):continue
            for c in columns[2]:
                if dot(a,c) or dot(b,c):continue
                count+=1
                # Canonicalize row and fixed-fibre parity exchanges. Leave
                # the three labelled columns in their prescribed order.
                canon=min(tuple(sorted((qe,min(q,tuple(-x for x in q))) for qe,q in
                     zip(m,zip(a,(s*y for y in b),(t*z for z in c))))) for s,t in product([1,-1],repeat=2))
                rows.add(canon)
    return count,rows
if __name__=='__main__':
    for matrix in quotient_matrices():
        n,rows=parity(matrix)
        print(json.dumps(dict(incidence=matrix,orthogonal_assignments=n,canonical_forms=len(rows))),flush=True)
