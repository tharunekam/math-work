"""Check all tetrahedron port shapes and every restriction of its edge support."""
from collections import Counter
from itertools import combinations,permutations
import json
def oriented_boundary(face):
    signs=Counter()
    for k in range(len(face)):
        s=face[:k]+face[k+1:]
        inversions=sum(i>j for i,j in combinations(s,2))
        signs[tuple(sorted(s))]+=(-1)**(k+inversions)
    return signs
counts=Counter()
for order in permutations(range(4)):
    bd=oriented_boundary(order)
    for n in (2,3,4):
        for faces in combinations(bd,n):
            J=Counter()
            for t in faces:
                for e,sgn in oriented_boundary(t).items():J[e]+=bd[t]*sgn
            J={e:v for e,v in J.items() if v}
            assert len(J)=={2:4,3:3,4:0}[n]
            assert set(map(abs,J.values()))<= {1}
            counts[f'port_with_{n}_faces']+=1
            for k in range(len(J)+1):
                for sub in combinations(J,k):
                    d=Counter()
                    for e in sub:
                        for v,sgn in oriented_boundary(e).items():d[v]+=sgn*J[e]
                    for p in (2,3):
                        is_cycle=all(x%p==0 for x in d.values())
                        assert is_cycle==(k in (0,len(J)))
                        counts['port_restriction_prime_checks']+=1
print(json.dumps(counts,indent=2))
