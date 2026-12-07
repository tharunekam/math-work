"""Check the projection-count obstruction for a weight-33 projective plane.
Normalize a basis of the nine dual columns. Every rank-three or rank-four
configuration then appears in the corresponding basis-fixed enumeration.
"""
from collections import Counter,defaultdict
from itertools import combinations_with_replacement,product
import json

def projective(n):
    return [v for v in product(range(3),repeat=n) if any(v) and next(z for z in v if z)==1]
def dot(a,b):return sum(x*y for x,y in zip(a,b))%3
def syndrome(points):
    return tuple(sum(v[i]*v[j] for v in points)%3 for i in range(len(points[0])) for j in range(i+1))
def opposite(a,b):
    return tuple((-x-y)%3 for x,y in zip(a,b))
Y=projective(4)
got={}
for r in (3,4):
    P=projective(r)
    basis=[tuple(int(i==j) for j in range(r)) for i in range(r)]
    ids=[P.index(b) for b in basis]
    s0=syndrome(basis)
    left=defaultdict(list)
    for A in combinations_with_replacement(range(len(P)),3):
        left[syndrome([P[i] for i in A])].append(A)
    normalized=set()
    for B in combinations_with_replacement(range(len(P)),6-r):
        s=syndrome([P[i] for i in B])
        for A in left.get(opposite(s0,s),[]):
            row=tuple(sorted(ids+list(B)+list(A)))
            if max(Counter(row).values())<=2:normalized.add(row)
    counter=Counter()
    for row in normalized:
        counts=Counter(row)
        R=sum(v==2 for v in counts.values())
        lifts=[P[i]+(0,)*(4-r) for i in row]
        m=Counter(sum(dot(y,f)==0 for f in lifts) for y in Y)
        assert all(x%3==0 for x in m)
        assert m[6]+3*m[9]==3+R
        assert R<=3 and (R<3 or m[9]>=1)
        exterior_upper=4*min(12,m[3])+5*m[6]+6*m[9]
        assert exterior_upper<75
        counter[(R,m[6],m[9],exterior_upper)]+=1
    got[r]={'basis_fixed_normalized_multisets':len(normalized),
            'projection_count_types':[[*k,n] for k,n in sorted(counter.items())]}
print(json.dumps({'nine_dual_columns_without_triples':got,
                  'minimum_positive_fibres_in_the_weight_33_case':20,
                  'plane_weight_upper_from_full_geometric_proof':32},indent=2))
