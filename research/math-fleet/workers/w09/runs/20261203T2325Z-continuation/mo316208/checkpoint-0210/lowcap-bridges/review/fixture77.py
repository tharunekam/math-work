"""Independent fixed-fixture audit by symbolic numerator roots and exact rational subset sums."""
from collections import defaultdict, Counter
from fractions import Fraction
from hashlib import sha256
from itertools import product
from math import lcm
from pathlib import Path
import json
import sympy as sp

HERE=Path(__file__).resolve().parent
BASE=HERE.parent.parent/'caps'
SOURCE=BASE/'bridge-pack-77b.jsonl'


def edge_terms(e):
    a,b=e
    if min(a,b)>=0:
        return {Fraction(a+b,2):Fraction(1,b-a)}
    u,l,sign=(a,-b,1) if b<0 else (b,-a,-1)
    return {Fraction(u+l):Fraction(sign,l),Fraction(u-l):Fraction(-sign,l)}


def audit():
    records=[json.loads(row) for row in SOURCE.read_text().splitlines()]
    x=min(records,key=lambda q:q['remaining'])
    fixed=set(map(tuple,x['edges']));slots=set(map(tuple,x['missing']))
    assert x['C']==77 and slots=={(2,0),(4,1),(6,0),(11,0),(11,1),(27,0),(39,1),(52,1),(56,0)}
    residue=Counter()
    for e in fixed:residue.update(edge_terms(e))
    assert not any(residue.values())
    HH={(a,b) for a,k in slots if k==0 for b,j in slots if j==1 and a!=b and (b,a) not in fixed}
    mids={Fraction(a+b,2) for a,b in HH}
    Z=sorted({u for u,k in slots});s=sp.symbols('s')
    options=[[0]+([1] if (u,0) in slots else [])+([-1] if (u,1) in slots else []) for u in Z]
    allowed=defaultdict(set);pure=set();num_polynomials=0
    for signs in product(*options):
        selected=[(u,g) for u,g in zip(Z,signs) if g]
        if len(selected)<2:continue
        # Use only active factors, so roots at inactive vertices cannot be introduced.
        den=sp.Poly(1,s)
        for u,_ in selected:den*=sp.Poly(s-u,s)
        p=sum((g*den.exquo(sp.Poly(s-u,s)) for u,g in selected),sp.Poly(0,s))
        assert not p.is_zero
        num_polynomials+=1
        for val in p.ground_roots():
            if val.q!=1 or val in mids:continue
            z=int(val)
            assert all(z!=u for u,g in selected)
            assert not sum((Fraction(g,z-u) for u,g in selected),Fraction())
            pure.add(z)
            for u,g in selected:
                per_vertex=lcm(*(abs(u-v) for v in Z if v!=u))
                assert per_vertex%abs(z-u)==0
                allowed[u,int(g<0)].add(z)
    all_arcs=set(HH);used_in={b for a,b in fixed};used_out={a for a,b in fixed}
    for u,k in slots:
        ps=allowed[u,k]|{z.numerator for z in mids if z.denominator==1}
        for z in ps:
            l=z-u
            if l<=0 or u-l not in ps:continue
            if -l in (used_out if k else used_in):continue
            e=(-l,u) if k else (u,-l)
            if e[::-1] not in fixed:all_arcs.add(e)
    by_pole=defaultdict(list)
    for e in sorted(all_arcs):
        for z,v in edge_terms(e).items():by_pole[z].append((e,v))
    exclusions=defaultdict(list)
    sizes=Counter()
    for z,terms in sorted(by_pole.items()):
        supports=set()
        for flags in product((0,1),repeat=len(terms)):
            chosen=[(e,v) for (e,v),flag in zip(terms,flags) if flag]
            es={e for e,v in chosen}
            if any(e[::-1] in es for e in es):continue
            if not sum((v for e,v in chosen),Fraction()):supports|=es
        for e,v in terms:
            if e not in supports:exclusions[e].append(str(z))
        sizes[len(terms)]+=1
    assert set(exclusions)==all_arcs
    data=dict(C=77,input_sha256=sha256(SOURCE.read_bytes()).hexdigest(),
      fixed_edges=len(fixed),missing=sorted(slots),signed_polynomials=num_polynomials,
      possible_high_arcs=len(HH),unique_high_midpoints=len(mids),integer_high_midpoints=sorted(int(z) for z in mids if z.denominator==1),
      pure_long_poles=sorted(pure),remaining_long_arcs=sorted(all_arcs-HH),total_candidates=len(all_arcs),
      local_term_count_histogram=dict(sizes),arcs_rejected_first_pass=len(exclusions),
      first_impossible_pole_for_each_arc=[dict(edge=e,pole=exclusions[e][0])for e in sorted(exclusions)],
      conclusion='No nonempty additional acyclic neutral arc set can be placed while keeping all fixed edges. Each possible arc is unsupported at a pole even before integrating other slots or choosing endpoints.')
    return data


if __name__=='__main__':
    print(json.dumps(audit(),indent=2))
