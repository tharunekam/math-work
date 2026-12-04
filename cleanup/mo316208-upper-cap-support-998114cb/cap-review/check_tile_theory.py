"""Independent arithmetic and finite trace checks for the restricted tile theory."""
import json
from collections import defaultdict
from fractions import Fraction
from itertools import product
from pathlib import Path
import sys

ROOT=Path(__file__).resolve().parent.parent
sys.path[:0]=[str(ROOT),str(ROOT/"allowed-upper"),str(ROOT/"cap-review")]
from cap_replay_review import Q
from replay_allowed import extract_upper
from check_replay import synthetic

M=[(-4,6),(-2,10),(4,0),(7,9),(9,-1),(11,13),(12,8),(13,7),(14,-4),(16,4),(20,16)]
TRIPLE=(2,-3,-6)
SHORT4=(1,-2,-3,-6)
LONG4=(-6,7,14,-21)


def slots(C):
    frozen=[(C+8*j-a,C+8*j-b) for j in range(60) for a,b in Q]
    return [set(range(C+10))-{e[k] for e in frozen} for k in (0,1)]


def emit(p,k,row):
    return {(p-k*d,p+k*d) for d in row}


def spin(u):
    return [(k if k<3 else 3+(k-3+1)%3) for k in (u[i] for i in (0,1,3,2,5,4))]


def degree_forest(C,s,z,fixed,extra):
    es=[(C+8*j-a,C+8*j-b) for j in range(70) for a,b in Q]
    es.extend((a+s if a>=0 else a,b+s if b>=0 else b) for a,b in fixed)
    es.extend(extra)
    g=dict(es)
    assert len(g)==len(es)==len({b for a,b in es})
    assert z not in g
    done=set()
    for a in g:
        v=a;visit=set()
        while v in g and v not in done:
            assert v not in visit
            visit.add(v);v=g[v]
        done.update(visit)


def main():
    data=json.loads((ROOT/"triage-upper/tile-moments.json").read_bytes())
    archived=json.loads((ROOT/"allowed-upper/allowed_maps.json").read_bytes())
    cores=json.loads((ROOT/"triage-upper/eight-corrections.json").read_bytes())
    HH=[[(a,b) for a,b in M if a>=0 and b>=0]]+[r["hh"] for r in cores]
    counts,phase_checks=0,0
    coeff=[]
    for C in range(26,221):
        o,i=slots(C)
        assert (len(o),len(i))==(C-8,C-9)
        raw=[sum(v**j for v in i)-sum(v**j for v in o) for j in (1,2)]
        assert raw==[13-C,-C*C+26*C+363]
        pc={(C-a,C-b) for a,b in Q}
        assert pc==emit(C-4,-1,LONG4)|emit(C-6,1,SHORT4)
        assert len(set(v for e in pc for v in e))==16
        no,ni=slots(C+8)
        assert no==o|{a for a,b in pc} and ni==i|{b for a,b in pc}
        assert o.isdisjoint({a for a,b in pc}) and i.isdisjoint({b for a,b in pc})
        for idx,hh in enumerate(HH):
            # Store the abstract high endpoints with no sign-based classification.
            aa=[9,14]+[a for a,b in hh]
            bb=[6,10]+[b for a,b in hh]
            x=sum(aa)-sum(bb);y=sum(a*a for a in aa)-sum(b*b for b in bb)
            if C==26:
                r=(y-x*x-20*x+532)%7
                coeff.append((x,y,r))
                assert data["coefficient_rows"][idx]==dict(x=x,y=y,obstruction_if_zero_mod7_displacement=r)
            for s in range(C%2,C+10,2):
                z=s+10;ma={a+s for a in aa};mb={b+s for b in bb}
                if not ma<=o or not mb<=i or z not in o-ma:continue
                ro=o-ma-{z};ri=i-mb
                assert len(ro)==len(ri)==C-(18 if idx==0 else 19)
                d1=sum(ri)-sum(ro)
                d2=sum(a*a for a in ri)-sum(a*a for a in ro)
                assert (d1,d2)==(13-C+x+z,-C*C+26*C+363+y+2*s*x+z*z)
                if d1%7==0:assert d2%7==coeff[idx][2]
                counts+=1
    # Meet-in-the-middle census rather than copying the archived 3^11 loop.
    by=defaultdict(list)
    for a in product((-1,0,1),repeat=5):
        by[sum(Fraction(v,k) for k,v in enumerate(a,1))].append(a)
    census=set()
    for b in product((-1,0,1),repeat=6):
        for a in by[-sum(Fraction(v,k) for k,v in enumerate(b,6))]:
            signed=tuple(d*v for d,v in enumerate(a+b,1) if v)
            if signed:census.add(signed)
    assert census==set(map(tuple,data["all_signed_neutral_relations_with_distinct_abs_k_le_11"]))
    partial=[]
    for r in data["partial_controls"]:
        C=r["C"];target=r["target_moments"];edges=[tuple(e) for e in r["quartet_and_basic"]]
        q=edges[:4];assert all(a+b==47 for a,b in q)
        assert edges[4:] and set(edges[4:])==emit(21,1,TRIPLE)
        n4=len(r["q_tile_seed"]);centers=[]
        for d in r["q_tile_seed"]:
            p=d["p"];k=d["scale"]*(-1 if d["reverse"] else 1)
            assert set(map(tuple,d["edges"]))==emit(p,k,SHORT4)
            centers.append((p,k));edges+=list(emit(p,k,SHORT4))
        degree_forest(C,0,10,M,edges)
        assert (C-22-4*n4)%3==0
        q1=sum(b-a for a,b in q)
        assert (target[0]-q1+20*sum(k for p,k in centers))%14==0
        assert (target[1]-47*q1+40*sum(p*k for p,k in centers))%28==0
        assert all((C-22-4*j)%3 or (j==0 and (target[1]-47*q1)%28) for j in range(n4))
        partial.append({"C":C,"q4_count":n4,"centers_and_signed_scales":centers})
    C,es,z=synthetic()
    u=extract_upper(C,es,z)
    for _ in range(6):
        es=es+[(C-a,C-b) for a,b in Q];C+=8
        u=spin(u)
        assert extract_upper(C,es,z)==u
        phase_checks+=1
    assert {tuple(spin(u)) for u in archived}==set(map(tuple,archived))
    print(json.dumps({"status":"pass","raw_widths":[26,220],"core_classes":coeff,
                      "admissible_direct_core_translations":counts,"short_integer_relations":sorted(census),
                      "acyclic_partial_Q4_checks":partial,"padding_slot_and_tile_checks":195,
                      "nonneutral_full_topology_spin_checks":phase_checks,"archived_map_spin_checks":30,
                      "candidate_cap_discovered":False},sort_keys=True))


if __name__=="__main__":main()
