"""Attach one center digit to each pentagon; import the frozen K arithmetic."""
from collections import Counter
from itertools import combinations,product
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'minkowski_pentagons'))
import pentagon_strata as K
K.U=[*K.U,(K.Z,K.Z)]
SITES=tuple(product(range(6),repeat=2))
FORMS=sorted({K.squared(p,q) for p,q in combinations(SITES,2)})
AREAS=sorted({K.projective(K.area(p,q,r)) for p,q,r in combinations(SITES,3)})
ANCHOR=Counter(K.squared(SITES[0],q) for q in SITES[1:])
MULTIPLICITIES=Counter(ANCHOR.values())
assert MULTIPLICITIES=={1:23,2:6} and sum(ANCHOR.values())==35
assert len(FORMS)==96 and len(FORMS)<=128

def equations(forms):
    raw={K.normal(p,q) for p,q in combinations(forms,2)}
    return sorted(e for e in raw if any(k!=K.Z for k in e[1:]))
E=equations(sorted(ANCHOR));F=equations(FORMS)

def duplicates():
    result=set()
    for p,q in combinations(SITES,2):
        a,b=K.difference(p,q)
        if b==(K.Z,K.Z):continue
        u,v=K.zmul(a,K.zconj(b));result.add(K.projective((K.znorm(b),K.neg(u),K.neg(v),K.znorm(a))))
    return result

if __name__=='__main__':
    import json
    print(json.dumps({'labels':len(SITES),'formal_distances':len(FORMS),'area_profiles':len(AREAS),
        'anchor_formal_distances':len(ANCHOR),'anchor_multiplicities':dict(MULTIPLICITIES),
        'nonconstant_anchor_planes':len(E),'nonconstant_global_planes':len(F),
        'duplicate_parameters':len(duplicates())},sort_keys=True))
