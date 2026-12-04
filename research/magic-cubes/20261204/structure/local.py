from itertools import combinations
from sympy import primerange

def primitive_patterns(q):
    cubes=set(pow(i,3,q) for i in range(q))
    # Normalize column shifts by subtraction. By symmetry every nonconstant start triple can be chosen this way.
    best=0
    first=None
    for u,v in combinations(range(1,q),2):
        rows = [x for x in cubes if (x+u)%q in cubes and (x+v)%q in cubes]
        for r in combinations(rows,3):
            n=len({(i+j)%q for i in r for j in (0,u,v)})
            if n>best:
                best=n
                first=(r,(0,u,v))
                if n==9:
                    return best,first
    return best,first

if __name__=='__main__':
    for q in [7,9,13,19,27,31,37,43,49,61,67,73,79,91,97,109,127]:
        print(q,*primitive_patterns(q))
