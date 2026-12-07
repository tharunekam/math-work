"""Verify coverage bounds and a surviving exponent pair in every open coarse cell."""
from collections import Counter, defaultdict
from fractions import Fraction
from functools import reduce
from math import gcd, prod
from operator import and_, or_
from pathlib import Path
import json
import sys

from stripe_720_closed import checked_rows
from stripe_720_density import coordinates
from stripe_720_hierarchy import image


def tree_bound(rays, edges):
    coords = coordinates(rays, columns=False)
    sizes = {q: n*n for q, (n, _) in coords.items()}
    domains = {q: table for q, (_, table) in coords.items()}
    all_bits = (1 << len(rays)) - 1
    # Every ray denotes a forbidden conjunction of its primary-coordinate tests.
    # Remove impossible rays and options violating a test that is already forced
    # on all the other coordinates. A weight counts concrete coordinate pairs.
    while True:
        possible = reduce(and_, (reduce(or_, d, 0) for d in domains.values()), all_bits)
        common = {q: reduce(and_, d, all_bits) for q,d in domains.items()}
        if possible & reduce(and_, common.values(), all_bits):
            return Fraction(0)
        changed = False
        for q,d in list(domains.items()):
            unary = possible & ~common[q]
            for h,m in common.items():
                if h != q:
                    unary &= m
            keep = Counter({m:w for m,w in d.items() if not m & unary})
            if not keep:
                return Fraction(0)
            changed |= len(keep) != len(d)
            domains[q] = keep
        if not changed:
            break
    options = {}
    for q,d in domains.items():
        compressed = Counter()
        for m,w in d.items():
            compressed[m & possible & ~common[q]] += w
        options[q] = list(compressed.items())
    graph = defaultdict(list)
    for p,q in edges:
        assert p != q and p in options and q in options
        both = possible & ~common[p] & ~common[q]
        for h,m in common.items():
            if h not in (p,q):
                both &= m
        graph[p].append((q,both))
        graph[q].append((p,both))
    assert len(edges) == len(options)-1
    visited = set()

    def contract(p, parent):
        assert p not in visited
        visited.add(p)
        weighted = [w for _,w in options[p]]
        for q,both in graph[p]:
            if q == parent:
                continue
            child = contract(q,p)
            for i,(m,_) in enumerate(options[p]):
                weighted[i] *= sum(w for (a,_),w in zip(options[q],child,strict=True)
                                   if not (m & a & both))
        return weighted

    cap = sum(contract(next(iter(options)), None))
    assert visited == set(options)
    return Fraction(cap, prod(sizes.values()))


def main():
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(100_000)
    folder = Path(__file__).resolve().parent
    def read(name):
        return json.loads((folder/name).read_text())
    original = read("stripe-720-density.json")
    earlier = read("stripe-720-closed-cells.json")
    hierarchy = read("stripe-720-hierarchy.json")
    data = read("stripe-720-tree-density.json")
    hulls = read("stripe-720-hulls.json")["cases"]
    expected = {(r["k"],r["l"]):r for r in hulls}
    for closed in earlier["formerly_open"]:
        del expected[tuple(closed)]
    all_rows = original["rows"][:]
    for stage in earlier["extensions"]:
        all_rows.extend(checked_rows(stage))
    assert len(all_rows) == hierarchy["baseline_rows"]
    all_rows.extend(hierarchy["extra_rows"])
    seed,modulus = int(hierarchy["seed"]),int(hierarchy["modulus"])
    assert len(all_rows)==1429 and prod(r[0] for r in all_rows)*6==modulus
    assert len(data["cases"])==len(expected)==25
    miss = Fraction(0)
    for case in data["cases"]:
        k,l = case["anchor"]
        hull = expected.pop((k,l))
        B,C,D = hull["basis"]
        u,v = hull["residue"]
        source = (k+4320*u,l+4320*v,4320*B,4320*C,4320*D)
        if [k,l] == hierarchy["base_coarse"]:
            assert list(source) == hierarchy["hull_source"] and len(hierarchy["remaining"])==1
            i,j = hierarchy["split"]
            source = (*hierarchy["remaining"][0],source[2]*i,
                      source[3]*j % (source[2]*i),source[4]*j)
        assert tuple(case["source"])==source
        q,r,B,C,D=source
        u,v,ex,ey=map(int,case["witness"])
        assert min(u,v)>=0 and (q+B*u+C*v, r+D*v)==(ex,ey)
        for p,*_ in all_rows:
            assert gcd((pow(2,ex,p)*pow(3,ey,p)*seed+1) % p,p)==1
        cap=tree_bound(image(all_rows,source),case["tree"])
        assert cap==Fraction(*map(int,case["upper"]))
        assert (B*D)%(4320**2)==0
        miss+=cap/(B*D//4320**2)/(4320*6)
    assert not expected
    covered=1-miss
    assert covered==Fraction(data["covered_lower_bound"])
    assert miss<Fraction(1,10_000_000)
    print("Coarse cells with explicit surviving exponent pairs",len(data["cases"]))
    print("Rigorous lower bound on covered stripe area",covered)
    print("Upper bound on uncovered stripe area",miss)


if __name__=="__main__":
    main()
