"""Project all possible extra observers for a rational triangle seed onto u.

The generic chart uses nonzero finite u and v. The two circle-seed endpoints
have their own grade. For an axis v=0 is the already counted center.
"""
from collections import defaultdict
from functools import lru_cache
from itertools import combinations
from pathlib import Path
import argparse
import json
import runpy
from flint import fmpz_poly

def adjacent(name):
    return runpy.run_path(str(Path(__file__).with_name(name)))

P=adjacent("triangle-real-pencil.py")
B=adjacent("triangle-real-boundary.py")
project=adjacent("project-four-spokes.py")["project_polynomials"]
U,V=P["U"],P["V"]
ONE=fmpz_poly([1])


def phase_poly(p):
    coeff=p.to_dict()
    assert all(j==0 for i,j in coeff)
    return fmpz_poly([int(coeff.get((i,0),0)) for i in range(1+p.degrees()[0])])


def angular_exclusions():
    pins,old,_,_,D=P["pin_data"]()
    tests=[D,U,*old,*[b-a for a,b in combinations(old,2)]]
    for p,q,r in combinations(pins,3):
        tests.append((q[0]-p[0])*(r[1]-p[1])-(q[1]-p[1])*(r[0]-p[0]))
    ban={}
    for q in tests:
        assert q
        for f,_ in q.factor()[1]:
            ban[str(f)]=f
    return list(ban.values())


def triangle_records(chart):
    angular=angular_exclusions()
    fixed=angular+[1+3*V*V]
    def simplify(q):
        if not q:
            return q
        q=q//q.term_content()
        for f in fixed:
            while q.degrees()[0]>=f.degrees()[0] and q.degrees()[1]>=f.degrees()[1] and q%f==0:
                q=q//f
        return q
    # Each frame reuses its common guards and named hue differences.
    cache={}
    def clean(q):
        key=tuple(sorted((a,int(b)) for a,b in q.to_dict().items()))
        if key not in cache:
            if len(cache)>7000:
                cache.clear()
            cache[key]=simplify(q)
        return cache[key]
    for norm,guards,groups in P["record_family"](chart):
        if any(not g for g in guards):
            yield None
        else:
            yield clean(norm),[clean(g) for g in guards],[[clean(x) for x in group] for group in groups if all(group)]


def phase_projection(chart):
    excluded=[phase_poly(q) for q in angular_exclusions()]
    def filter_phase(m):
        p=phase_poly(m)
        assert p
        if p.degree()<1:
            return ONE
        p=p//p.gcd(p.derivative())
        for f in excluded:
            if p%f==0:
                p=p//f
        return p//p.content() if p.degree()>0 else ONE
    wild=[]
    table=defaultdict(list)
    for i,data in enumerate(triangle_records(chart)):
        if data is None:
            continue
        factors,always=project(*data,filter_phase)
        if always:
            wild.append(i)
        else:
            for q in factors:
                if B["has_real_root"](q):
                    table[q].append(i)
    refined=None
    if len(wild)>=10:
        # Ten records must either include an isolated incidence, or
        # lie at the intersection of two distinct irreducible curves.
        curves={}
        curve_ids=defaultdict(set)
        global_ids=[]
        wild_ids=set(wild)
        for rid,data in enumerate(triangle_records(chart)):
            if rid not in wild_ids:
                continue
            active={}
            factors,always=project(*data,filter_phase,active)
            assert always
            if "global" in active:
                global_ids.append(rid)
                continue
            for key,f in active.items():
                curves[key]=f
                curve_ids[key].add(rid)
            for q in factors:
                if B["has_real_root"](q):
                    table[q].append(rid)
        largest=max([len(global_ids)]+[len(global_ids)+len(ids) for ids in curve_ids.values()])
        if largest>=10:
            raise ValueError(("one generic component supports ten records",chart,largest))
        edges=defaultdict(list)
        keys=list(curves)
        for i,j in combinations(range(len(keys)),2):
            f,g=curves[keys[i]],curves[keys[j]]
            m=f.resultant(g,1)
            assert m
            p=filter_phase(m)
            if p.degree()>0:
                for t,_ in p.factor()[1]:
                    q=tuple(map(int,t))
                    if B["has_real_root"](q):
                        edges[q].append((i,j))
                        table[q]
        refined={"globally_unrestricted":global_ids,"components":len(curves),"largest_component":largest,
                 "intersection_phases":len(edges)}
    if refined is None:
        supports=[{"phasePolynomial":q,"ids":sorted(set(wild+ids))} for q,ids in sorted(table.items())
                  if len(wild)+len(ids)>=10]
    else:
        # Through a fixed point, every pair of distinct components has the
        # selected phase in its resultant. Enumerate maximal graph cliques;
        # per-clique unions preserve record identities shared across curves.
        supports=[]
        for q,ids in sorted(table.items()):
            base=set(ids)|set(global_ids)
            neighbor=[set() for _ in keys]
            for i,j in edges[q]:
                neighbor[i].add(j)
                neighbor[j].add(i)
            eligible=set(base) if len(base)>=10 else set()
            def clique(possible,earlier,active):
                if not possible and not earlier:
                    if len(active)>=10:
                        eligible.update(active)
                    return
                pivot=max(possible|earlier,key=lambda i:len(possible&neighbor[i]))
                for i in tuple(possible-neighbor[pivot]):
                    clique(possible&neighbor[i],earlier&neighbor[i],active|curve_ids[keys[i]])
                    possible.remove(i)
                    earlier.add(i)
            clique(set(range(len(keys))),set(),base)
            if eligible:
                supports.append({"phasePolynomial":q,"ids":sorted(eligible)})
    return {"chart":chart,"words":i+1,"wild":wild,"realFactors":len(table),**({"refined":refined} if refined else {}),"supports":supports}


def rows(q):
    if not q:
        return []
    coeff=q.to_dict()
    return [[str(coeff.get((i,j),0)) for i in range(1+max([i for (i,k) in coeff if k==j],default=-1))]
            for j in range(1+q.degrees()[1])]


if __name__=="__main__":
    cli=argparse.ArgumentParser()
    cli.add_argument("chart",type=int)
    cli.add_argument("--export")
    args=cli.parse_args()
    if args.export:
        d=json.loads(Path(args.export).read_text())
        assert d["chart"]==args.chart
        ids=set(i for s in d["supports"] for i in s["ids"])
        for i,data in enumerate(triangle_records(args.chart)):
            if i not in ids:
                continue
            assert data is not None
            norm,guards,groups=data
            print(json.dumps({"id":i,"r":rows(norm),"forbidden":[rows(g) for g in guards],
                              "options":[[rows(g) for g in group] for group in groups]},separators=(",",":")))
    else:
        print(json.dumps(phase_projection(args.chart),separators=(",",":")))


