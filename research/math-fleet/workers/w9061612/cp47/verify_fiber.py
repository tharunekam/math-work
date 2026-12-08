"""Certificate for CP40 binary words whose common rank two pins both angles.

Run with word, marked-site key (01234 or 014), CP40 data, W05 audit, and CP43 verifier.
"""
import hashlib
import importlib.util
import itertools
import json
import sys
from collections import defaultdict
from pathlib import Path

import sympy as sp


def load_module(name,path):
    spec = importlib.util.spec_from_file_location(name,path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def model_on_curve(row,ranks,audit,base):
    class FiberAnchors(base.SixAnchors):
        def patterns(self,site,ranks):
            known = dict(zip(ranks,self.lengths))
            missing = sorted(set(range(1,9))-known.keys())
            assert 0 < len(missing) <= 3
            bounds = [self.bounds[base.cyclic_pair(i,site)] for i in base.ANCHORS]
            for pattern in itertools.product(*(range(lo,hi+1) for lo,hi in bounds)):
                labels = dict(zip(base.ANCHORS,pattern))
                equations = []
                for coeff,constant in self.relations:
                    # The CP43 checker accepts three unknown columns. When only
                    # two or one rank is missing, the unused columns remain zero.
                    entries = [base.ZERO]*3
                    for i,p in coeff.items():
                        label = labels[i]
                        if label in known:
                            constant += p*known[label]
                        else:
                            entries[missing.index(label)] += p
                    equations.append(tuple(entries+[constant]))
                yield pattern,tuple(equations)

    model = FiberAnchors.__new__(FiberAnchors)
    intervals = row["ranks"]
    model.bounds = {
        (i,j):tuple(map(int,intervals[2*(6*i+j-1):2*(6*i+j)]))
        for i in range(13) for j in range(1,7)
    }
    forms = audit.coordinate_lengths(tuple(row["J"]),row["mask"],row["word"])
    groups = defaultdict(list)
    for k,form in forms.items():
        groups[form].append(k)
    assert len(forms) == 26 and len(groups) == len(ranks)
    model.known_group = {k:i for i,keys in enumerate(groups.values()) for k in keys}
    powers = tuple(max(abs(a[i]) for f in groups for a,c in f) for i in (0,1))
    x,y = audit.x,audit.y
    numerators = [sum((c*audit.num(a,powers) for a,c in f),audit.Z).as_expr() for f in groups]
    denominator = (1+x*x)**powers[0] * (1+y*y)**powers[1]

    (first,second), = [(i,j) for i,j in itertools.combinations(range(len(ranks)),2) if ranks[i] == ranks[j]]
    assert ranks[first] == 2
    forced = (numerators[first]-numerators[second])/denominator
    product = 4*(x*x*y-2*x-y)*(3*x*x*y-2*x+y)/((1+x*x)**2*(1+y*y))
    assert any(sp.cancel(forced-sign*product) == 0 for sign in (-1,1))
    # In the inherited angle domain x is positive and below 1/4, and y>0.
    # The first factor is (x²−1)y−2x < 0. Therefore y=2x/(1+3x²).
    y_on_curve = 2*x/(1+3*x*x)
    fractions = []
    for numerator in numerators:
        value = sp.cancel((numerator/denominator).subs(y,y_on_curve))
        num_den = []
        for p in sp.fraction(value):
            terms = sp.Poly(p,x).terms()
            assert all(i%2 == 0 for (i,),c in terms)
            num_den.append(base.poly(sum(c*base.T**(i//2) for (i,),c in terms)))
        fractions.append(num_den)
    scale = base.ONE
    for _,den in fractions:
        scale = scale.lcm(den)
    assert not base.has_root(base.interior_part(scale))
    model.lengths = [num*scale.exquo(den) for num,den in fractions]
    assert model.lengths[first] == model.lengths[second]
    _,b,c = base.ANCHORS[:3]
    model.gbb,model.gcc,model.gbc = model.gram(b,b),model.gram(c,c),model.gram(b,c)
    model.basis = model.gbb*model.gcc-model.gbc**2
    model.relations = [model.anchor_relation(i) for i in base.ANCHORS[3:]]
    return model


def main():
    word, marked = sys.argv[1:3]
    results,audit_path,verifier_path = map(Path,sys.argv[3:])
    assert hashlib.sha256(verifier_path.read_bytes()).hexdigest() == "a7550a02cf6f7f329a2c6c0120f62688e0d3cd267ce8f6764fd9a367ebf19ebf"
    base = load_module("cp43",verifier_path)
    base.read_blob(audit_path,base.AUDIT_BLOB)
    data = base.read_blob(results,base.RESULTS_BLOB)
    audit = load_module("w05_audit",audit_path)
    marked_sites = list(map(int,marked))
    row, = [r for r in json.loads(data) if r["word"] == word and r["J"] == marked_sites and r["mask"] == 19]
    assert row["arity"] == 2 and row["survivors"] and row["path_crosscheck"] and row["process_exit_code"] == 0
    certificates = []
    for ranks in row["survivors"]:
        model = model_on_curve(row,ranks,audit,base)
        live,stages = model.enumerate(ranks)
        assert not live
        certificates.append({"ranks":ranks,"stages":stages,"excluded_for_18_sites":True})
        base.determinant.cache_clear()
    print(json.dumps({"word":word,"marked":marked_sites,"mask":19,"assignments":certificates},indent=2))


if __name__ == "__main__":
    main()
