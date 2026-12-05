"""Expand the universal cofactor relation over Z and bound every primitive collision vector."""
from collections import Counter
from functools import reduce
from itertools import combinations, permutations
from math import gcd
import hashlib,json

def signed_minor(missing):
    columns=[c for c in range(5) if c!=missing]
    out=Counter()
    for row in permutations(columns):
        inversions=sum(x>y for x,y in combinations(row,2))
        exp=[0]*6
        for i,c in enumerate(row[1:]):
            if c:exp[2*i+(c>=3)]=1 if c%2 else -1
        out[tuple(exp)]+=(-1)**(missing+inversions)
    return {e:n for e,n in out.items() if n}

def product(a,b):
    out=Counter()
    for x,n in a.items():
        for y,m in b.items():
            out[tuple(t+u for t,u in zip(x,y,strict=True))]+=n*m
    return out

def check(c):
    left=product(signed_minor(1),signed_minor(2))
    right=product(signed_minor(3),signed_minor(4))
    poly={e:left[e]-c*right[e] for e in left.keys()|right.keys() if left[e]!=c*right[e]}
    assert sum(poly.values())==0
    ordinary=Counter();invariant=Counter();contents=Counter();primitive=set()
    for x,y in combinations(sorted(poly),2):
        delta=tuple(a-b for a,b in zip(x,y,strict=True))
        content=reduce(gcd,delta,0);contents[content]+=1
        v=tuple(t//content for t in delta);primitive.add(v)
        norm=sum(t*t for t in v)
        q=norm+sum(v[::2])**2+sum(v[1::2])**2
        ordinary[norm]+=1;invariant[q]+=1
    assert len(poly)==697 and len(primitive)==10760
    assert sum(contents.values())==242556 and max(contents)<=4
    assert max(ordinary)==33 and max(invariant)==34
    raw=json.dumps([[e,n] for e,n in sorted(poly.items())],separators=(',',':')).encode()
    return dict(c=c,support=len(poly),poly_sha256=hashlib.sha256(raw).hexdigest(),pairs=sum(contents.values()),
                primitive_directions=len(primitive),max_content=max(contents),ordinary_squared_norms=ordinary,
                four_row_squared_norms=invariant,content_histogram=contents)
if __name__=='__main__':
    print(json.dumps(dict(signs=[check(5),check(-5)],full_rank_bound=34**3//4,
                          lower_rank_bound_squared=33**5,free_lattice_metric_determinant=16),indent=2))
