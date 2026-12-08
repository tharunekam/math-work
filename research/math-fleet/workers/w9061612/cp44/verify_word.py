"""Exclude the sole W05 survivor for unary word 0220200220220 by planar Gram rank."""
from collections import defaultdict
from importlib.util import module_from_spec, spec_from_file_location
from itertools import combinations, product
from pathlib import Path
import hashlib
import json
import sympy as sp

SOURCE = Path("research/math-fleet/workers/w05/runs/20261203T2355Z-jsp000899")
QUARTET = (0,1,6,8)
RANKS = (8,2,3,7,6)

def checked(path, expected):
    raw = path.read_bytes()
    assert hashlib.sha1(f"blob {len(raw)}\0".encode() + raw).hexdigest() == expected
    return raw

def key(a,b):
    return (a,b-a) if b-a <= 6 else (b,13+a-b)

def gram(a,b,c,d,e,f):
    v,w,h = a+b-d,a+c-e,b+c-f
    return 8*a*b*c + 2*v*w*h - 2*a*h*h - 2*b*w*w - 2*c*v*v

def main():
    audit_path = SOURCE / "resume_20261205/guarded_256_33/audit_256.py"
    checked(audit_path, "c45d375119571d8437c64384377a27fd10604e4f")
    spec = spec_from_file_location("w05_audit", audit_path)
    audit = module_from_spec(spec)
    spec.loader.exec_module(audit)
    data = checked(SOURCE / "resume_20261206/w05-hosted-47666021395-1/new-word-results40.json",
                   "50fed7264de8a6dd8985d4d4b846573fe3a55b0a")
    row, = [r for r in json.loads(data) if r["word"] == "0220200220220"
            and r["J"] == [0,1,2,3,4] and r["mask"] == 19]
    assert row["survivors"] == [list(RANKS)]
    forms = audit.coordinate_lengths(tuple(row["J"]),row["mask"],row["word"])
    groups = defaultdict(list)
    for edge,form in forms.items():
        groups[form].append(edge)
    assert len(forms) == 26 and len(groups) == 5
    c,t,u = sp.symbols("c t u")
    lengths = {}
    intervals = {}
    for a,b in combinations(range(13),2):
        i,j = key(a,b)
        index = 2*(6*i+j-1)
        intervals[i,j] = tuple(map(int,row["ranks"][index:index+2]))
    for rank,(form,edges) in zip(RANKS,groups.items()):
        assert all(h[1] == 0 for h, weight in form)
        lengths[rank] = sp.expand(sum(weight*sp.chebyshevt(abs(h[0]),c) for h,weight in form))
        for edge in edges:
            lo,hi = intervals[edge]
            assert lo <= rank <= hi
            intervals[edge] = (rank,rank)
    assert [lengths[k] for k in RANKS] == [1,2-2*c,-8*c**3+8*c**2,
        4*c**2-4*c+1,16*c**4-16*c**3-4*c**2+4*c+1]
    # Rank 7 < rank 8 first forces 0<c<1. Rank 2 < rank 3 then gives
    # c>1/2. Rank 3 < rank 6 gives c>15/17, since the cubic factor
    # is strictly increasing above 1/2 and is negative at 15/17.
    assert sp.expand(lengths[7]-(2*c-1)**2) == 0
    assert sp.expand(lengths[3]-lengths[2]-2*(1-c)*(4*c*c-1)) == 0
    cubic = 8*c**3-6*c-1
    assert sp.expand(lengths[6]-lengths[3]-(2*c-1)*cubic) == 0
    assert sp.expand(sp.diff(cubic,c)-6*(2*c-1)*(2*c+1)) == 0
    assert cubic.subs(c,sp.Rational(15,17)) < 0
    # Parametrize c=(15+17t)/(17+17t), t>0. The unknown shortest
    # squared distance is strictly between zero and the rank-2 length.
    # Parametrize it as (2-2c)u/(1+u), u>0, with a common positive
    # denominator D^4*(1+u) for every squared length in the determinant.
    N,D = 15+17*t,17+17*t
    scaled = {1:sp.Poly(2*(D-N)*u*D**3,t,u)}
    for k,L in lengths.items():
        p = sp.Poly(L,c)
        scaled[k] = sp.Poly((1+u)*sum(a*N**i*D**(4-i) for (i,),a in p.terms()),t,u)
    options = [range(lo,hi+1) for a,b in combinations(QUARTET,2)
               for lo,hi in [intervals[key(a,b)]]]
    cases = []
    for ranks in product(*options):
        determinant = gram(*(scaled[k] for k in ranks))
        coeffs = determinant.coeffs()
        assert coeffs and (all(a>0 for a in coeffs) or all(a<0 for a in coeffs))
        cases.append({"ranks":ranks,"sign":1 if coeffs[0]>0 else -1,
                      "nonzero_coefficients":len(coeffs),
                      "smallest_absolute_coefficient":str(min(abs(a) for a in coeffs))})
    assert len(cases) == 4
    print(json.dumps({"word":row["word"],"marked":row["J"],"mask":row["mask"],
        "excluded_assignment":RANKS,"quadruple":QUARTET,"edge_order":list(combinations(QUARTET,2)),
        "quartet_cases":cases,"all_cp40_survivors_for_this_word_excluded":True,
        "full_original_proved":False},indent=2))

if __name__ == "__main__":
    main()
