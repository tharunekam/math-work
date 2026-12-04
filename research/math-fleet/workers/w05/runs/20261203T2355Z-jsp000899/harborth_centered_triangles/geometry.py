from collections import Counter
from itertools import combinations,product
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'harborth_triangles'))
import strata as H
H.B=[(H.Z,H.Z),((6,0),H.Z),((3,0),(0,3)),((3,0),(0,1))]
H.SITES=tuple(product(range(8),range(4)))
SITES=H.SITES
FORMS=sorted({H.squared(p,q) for p,q in combinations(SITES,2)})
AREAS=sorted({H.proj(H.area(p,q,r)) for p,q,r in combinations(SITES,3)})
E=sorted({e for e in (H.normal(a,b) for a,b in combinations(FORMS,2)) if any(v!=H.Z for v in e[1:])})

def profile():
    return {'labels':len(SITES),'distances':len(FORMS),'areas':len(AREAS),'global_planes':len(E),'anchor_multiplicities':{
        str(p):dict(Counter(Counter(H.squared(p,q) for q in SITES if q!=p).values())) for p in ((0,0),(4,0),(0,3),(4,3))}}
if __name__=='__main__':
    import json
    print(json.dumps(profile(),sort_keys=True))
