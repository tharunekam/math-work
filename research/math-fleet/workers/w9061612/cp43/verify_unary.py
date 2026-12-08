"""Verified necessary conditions for the first surviving CP40 unary word.

Run with the byte-exact CP40 result file and W05's audit_256.py as arguments.
The output is a conditional exclusion of this graph word, not the full theorem.
"""
import hashlib
import importlib.util
import itertools
import json
import sys
from collections import defaultdict
from functools import lru_cache
from pathlib import Path

import sympy as sp

T = sp.symbols("t")
LIMIT = sp.Rational(1, 16)
ANCHORS = (1, 2, 3, 7, 8, 9)
EXTERIOR_SITES = (0, 10, 11, 12, 6, 4, 5)
COUNT = 13
WORD = "0110100110110"
RANK_COUNT = 8
EXPECTED_REMAINDER = (8, 1, 2, 7, 6)
RESULTS_BLOB = "50fed7264de8a6dd8985d4d4b846573fe3a55b0a"
AUDIT_BLOB = "c45d375119571d8437c64384377a27fd10604e4f"


def poly(expr):
    return sp.Poly(expr, T, domain=sp.ZZ)


ZERO, ONE = poly(0), poly(1)


def read_blob(path, expected):
    data = path.read_bytes()
    git_header = f"blob {len(data)}\0".encode()
    assert hashlib.sha1(git_header + data).hexdigest() == expected
    return data


def cyclic_pair(i, j):
    a, b = sorted((i, j))
    return (a, b-a) if b-a <= 6 else (b, COUNT+a-b)


@lru_cache(None)
def interior_part(p):
    """Only the roots in the open interval matter, and multiplicity is irrelevant."""
    if p.is_zero:
        return p
    p = p.sqf_part()
    return p.exquo(p.gcd(poly(T*(16*T-1)))).primitive()[1]


@lru_cache(None)
def has_root(p):
    return p.is_zero or (p.degree() > 0 and p.count_roots(0, LIMIT) > 0)


@lru_cache(None)
def determinant(matrix):
    if not matrix:
        return ONE
    if len(matrix) == 1:
        return matrix[0][0]
    total = ZERO
    for i, value in enumerate(matrix[0]):
        if not value.is_zero:
            minor = tuple(row[:i]+row[i+1:] for row in matrix[1:])
            total += (-1)**i * value * determinant(minor)
    return total


def necessary_minors(matrix, current=ZERO):
    # If M z + c = 0, the augmented column c is in the span of M.
    active = [i for i in range(3) if any(not row[i].is_zero for row in matrix)]
    columns = active + [3]
    for rows in itertools.combinations(matrix, len(columns)):
        minor = determinant(tuple(tuple(row[i] for i in columns) for row in rows))
        if minor.is_zero:
            continue
        current = current.gcd(interior_part(minor))
        if not has_root(current):
            break
    return current


def remove_forbidden(current, difference, denominator):
    # At a nonsingular pivot, two different distance ranks have different values.
    if difference.is_zero:
        return current.gcd(interior_part(denominator))
    if current.is_zero:
        return current
    bad = current.gcd(interior_part(difference))
    if bad.degree() <= 0:
        return current
    bad = bad.exquo(bad.gcd(interior_part(denominator)))
    return current.exquo(bad)


class SixAnchors:
    def __init__(self, row, audit):
        ranges = row["ranks"]
        self.bounds = {
            (i,j): tuple(map(int,ranges[2*(6*i+j-1):2*(6*i+j)]))
            for i in range(COUNT) for j in range(1,7)
        }
        forms = audit.coordinate_lengths(tuple(row["J"]),row["mask"],row["word"])
        groups = defaultdict(list)
        for key, form in forms.items():
            groups[form].append(key)
        assert len(forms) == 26 and len(groups) == 5
        self.known_group = {key: i for i, keys in enumerate(groups.values()) for key in keys}
        # A common positive scale (1+x^2)^4 clears denominators. Put t=x^2.
        self.lengths = []
        for form in groups:
            value = sum((co*audit.num(angle,(4,0)) for angle,co in form),audit.Z)
            assert all(i%2 == 0 and j == 0 for (i,j),c in value.terms())
            self.lengths.append(poly(sum(c*T**(i//2) for (i,j),c in value.terms())))
        a,b,c = ANCHORS[:3]
        self.gbb = self.gram(b,b)
        self.gcc = self.gram(c,c)
        self.gbc = self.gram(b,c)
        self.basis = self.gbb*self.gcc - self.gbc**2
        self.relations = [self.anchor_relation(i) for i in ANCHORS[3:]]

    def distance(self,i,j):
        return ZERO if i == j else self.lengths[self.known_group[cyclic_pair(i,j)]]

    def gram(self,i,j):
        a = ANCHORS[0]
        return self.distance(a,i)+self.distance(a,j)-self.distance(i,j)

    def anchor_relation(self,site):
        # For any X, the vector of D(X,i)-D(X,a)-D(a,i) lies in the
        # two-dimensional column space of the Gram matrix of the anchors.
        a,b,c = ANCHORS[:3]
        u = self.gram(site,b)*self.gcc - self.gram(site,c)*self.gbc
        v = self.gram(site,c)*self.gbb - self.gram(site,b)*self.gbc
        coeff = {a:-self.basis+u+v, b:-u, c:-v, site:self.basis}
        constant = -sum((p*self.distance(a,i) for i,p in coeff.items()),ZERO)
        common = constant
        for p in coeff.values():
            common = common.gcd(p)
        assert not has_root(interior_part(common))
        return {i:p.exquo(common) for i,p in coeff.items()}, constant.exquo(common)

    def patterns(self,site,ranks):
        known = dict(zip(ranks,self.lengths))
        missing = sorted(set(range(1,9))-known.keys())
        assert len(missing) == 3
        bounds = [self.bounds[cyclic_pair(i,site)] for i in ANCHORS]
        for pattern in itertools.product(*(range(lo,hi+1) for lo,hi in bounds)):
            labels = dict(zip(ANCHORS,pattern))
            matrix = []
            for coefficients,constant in self.relations:
                row = [ZERO]*3
                for anchor, coefficient in coefficients.items():
                    label = labels[anchor]
                    if label in known:
                        constant += coefficient*known[label]
                    else:
                        row[missing.index(label)] += coefficient
                matrix.append(tuple(row+[constant]))
            yield pattern,tuple(matrix)

    def projections(self,pattern,values,den):
        a,b,c = ANCHORS[:3]
        da,db,dc = [values[r] for r in pattern[:3]]
        return da,da-db+den*self.distance(a,b),da-dc+den*self.distance(a,c)

    def metric_constraints(self,ranks,sites,patterns,values,den,current):
        projections = []
        for pattern in patterns:
            da,u,v = self.projections(pattern,values,den)
            radius = 2*self.basis*da*den - self.gcc*u*u + 2*self.gbc*u*v - self.gbb*v*v
            current = current.gcd(interior_part(radius))
            if not has_root(current):
                return current
            projections.append((u,v))
        for i,j in itertools.combinations(range(len(sites)),2):
            key = cyclic_pair(sites[i],sites[j])
            if key in self.known_group:
                allowed = [ranks[self.known_group[key]]]
            else:
                low,high = self.bounds[key]
                allowed = range(low,high+1)
            if not all(r in values for r in allowed):
                continue
            u = projections[i][0]-projections[j][0]
            v = projections[i][1]-projections[j][1]
            lhs = self.gcc*u*u - 2*self.gbc*u*v + self.gbb*v*v
            union = ONE
            for label in allowed:
                p = interior_part(lhs-2*self.basis*den*values[label])
                if p.is_zero:
                    union = ZERO
                    break
                union = union.lcm(p)
            current = current.gcd(union)
            if not has_root(current):
                break
        return current

    def ranked_test(self,ranks,sites,patterns,matrix,current):
        known = dict(zip(ranks,self.lengths))
        missing = sorted(set(range(1,9))-known.keys())
        used = sorted({missing.index(r) for pattern in patterns for r in pattern if r not in known})
        if not used:
            return current
        exceptional = None
        for rows in itertools.combinations(matrix,len(used)):
            square = tuple(tuple(row[i] for i in used) for row in rows)
            den = determinant(square)
            if den.is_zero:
                continue
            singular = interior_part(den)
            if exceptional is not None:
                new = exceptional.gcd(singular)
                if new == exceptional or exceptional.degree() <= 0:
                    continue
                exceptional = new
            else:
                exceptional = singular
            # Cramer's rule is used after multiplication by the pivot determinant.
            # Pivot zeros are retained whenever a strict rank inequality is applied.
            values = {r:p*den for r,p in known.items()}
            for j,index in enumerate(used):
                changed = tuple(row[:j]+(-full[-1],)+row[j+1:] for row,full in zip(square,rows))
                values[missing[index]] = determinant(changed)
            for i,j in itertools.combinations(sorted(values),2):
                current = remove_forbidden(current,values[j]-values[i],den)
                if not has_root(current):
                    return current
            current = self.metric_constraints(ranks,sites,patterns,values,den,current)
            if not has_root(current):
                break
        return current

    def local_candidates(self,site,ranks):
        survivors = []
        for pattern,matrix in self.patterns(site,ranks):
            current = necessary_minors(matrix)
            if has_root(current):
                current = self.ranked_test(ranks,[site],[pattern],matrix,current)
            if has_root(current):
                survivors.append((pattern,matrix,current))
        return survivors

    def enumerate(self,ranks):
        live = [([],(),ZERO)]
        stages = []
        for i,site in enumerate(EXTERIOR_SITES):
            candidates = self.local_candidates(site,ranks)
            updated = []
            for old,matrix,roots in live:
                for pattern,extra,bound in candidates:
                    # Three distinct anchors equidistant from two distinct sites
                    # would all lie on the same perpendicular bisector.
                    if any(sum(a == b for a,b in zip(prior,pattern)) >= 3 for prior in old):
                        continue
                    current = roots.gcd(bound)
                    if not has_root(current):
                        continue
                    new_matrix = matrix+extra
                    new_patterns = old+[pattern]
                    if i:
                        current = necessary_minors(new_matrix,current)
                        if has_root(current):
                            current = self.ranked_test(ranks,EXTERIOR_SITES[:i+1],new_patterns,new_matrix,current)
                    if has_root(current):
                        updated.append((new_patterns,new_matrix,current))
            live = updated
            stages.append({"site":site,"local_patterns":len(candidates),"joint_patterns":len(live)})
            if not live:
                break
        return live,stages

def solve_in_residue_field(matrix,factor,known):
    """Exact Gaussian elimination in Q[t]/factor, including every affine equation."""
    missing = sorted(set(range(1,9))-known.keys())
    rows = [[p.to_field().rem(factor) for p in r] for r in matrix]
    pivots = {}
    next_row = 0
    for col in range(len(missing)):
        pivot = next((k for k in range(next_row,len(rows)) if not rows[k][col].is_zero),None)
        if pivot is None:
            continue
        rows[pivot],rows[next_row] = rows[next_row],rows[pivot]
        inv = rows[next_row][col].invert(factor)
        rows[next_row] = [(p*inv).rem(factor) for p in rows[next_row]]
        for i,row in enumerate(rows):
            if i == next_row or row[col].is_zero:
                continue
            mult = row[col]
            rows[i] = [(u-mult*v).rem(factor) for u,v in zip(row,rows[next_row])]
        pivots[col] = next_row
        next_row += 1
    assert len(pivots) == 3
    assert not any(all(v.is_zero for v in r[:3]) and not r[-1].is_zero for r in rows)
    values = {k:v.to_field().rem(factor) for k,v in known.items()}
    for col,i in pivots.items():
        values[missing[col]] = -rows[i][-1]
    assert len(set(values.values())) == RANK_COUNT
    return values


def external_signatures(model,matrix,roots,ranks):
    # This exact factor is the only possible root set after all seven exterior sites.
    f = poly(17*T**8-680*T**7+6188*T**6-19448*T**5+24310*T**4-12376*T**3+2380*T**2-136*T+1).to_field()
    assert roots.monic() == f.monic() and f.is_irreducible
    assert f.count_roots(0,LIMIT) == 1 and not model.basis.rem(f).is_zero
    values = solve_in_residue_field(matrix,f,dict(zip(ranks,model.lengths)))
    signatures = []
    a,b,c = ANCHORS[:3]
    for triple in itertools.product(range(1,9),repeat=3):
        da,u,v = model.projections(triple,values,ONE)
        u,v = u.rem(f),v.rem(f)
        radius = 2*model.basis*da - model.gcc*u*u + 2*model.gbc*u*v - model.gbb*v*v
        if not radius.rem(f).is_zero:
            continue
        labels = dict(zip((a,b,c),triple))
        for anchor,(coeff,constant) in zip(ANCHORS[3:],model.relations):
            partial = constant + sum((coeff[i]*values[labels[i]] for i in (a,b,c)),ZERO)
            allowed = [r for r,value in values.items() if (partial+coeff[anchor]*value).rem(f).is_zero]
            if not allowed:
                break
            assert len(allowed) == 1
            labels[anchor] = allowed[0]
        else:
            signatures.append("".join(str(labels[i]) for i in ANCHORS))
    # Distances to three noncollinear anchors determine a planar point. All six
    # anchors and all exterior points are distinct. An 18-site example needs 12.
    assert len(set(s[:3] for s in signatures)) == len(signatures) == 11
    return {"minimal_polynomial_descending":[int(a) for a in f.all_coeffs()],
            "possible_exterior_signatures":signatures,
            "external_upper_bound":len(signatures),"total_upper_bound":6+len(signatures)}


def main():
    raw_path, audit_path = map(Path,sys.argv[1:])
    raw = read_blob(raw_path,RESULTS_BLOB)
    read_blob(audit_path,AUDIT_BLOB)
    spec = importlib.util.spec_from_file_location("w05_audit",audit_path)
    audit = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(audit)
    row, = [r for r in json.loads(raw) if r["word"] == WORD and r["J"] == [0,1,2,3,4] and r["mask"] == 19]
    assert row["process_exit_code"] == 0 and row["path_crosscheck"] and len(row["survivors"]) == 4
    model = SixAnchors(row,audit)
    result = []
    for ranks in row["survivors"]:
        live,stages = model.enumerate(ranks)
        entry = {"ranks":ranks,"stages":stages}
        if tuple(ranks) == EXPECTED_REMAINDER:
            assert len(live) == 1
            patterns,matrix,roots = live[0]
            entry["sole_surviving_pattern"] = ["".join(map(str,pattern)) for pattern in patterns]
            entry["extension_certificate"] = external_signatures(model,matrix,roots,ranks)
        else:
            assert not live
        entry["excluded_for_18_sites"] = True
        result.append(entry)
    print(json.dumps({"word":WORD,"anchors":ANCHORS,"assignments":result},indent=2))


if __name__ == "__main__":
    main()
