"""Promote only an actually complete C181 direct candidate to owner orbit data.

This is a fail-closed preparation tool, not a proof or a publisher. It recomputes
all mathematical properties from literal edges; claimed scores are not trusted.
It emits a high cap only when exactly one high source and sink remain and all
degree, rational-function, and infinite-tail cycle checks pass.
"""
import argparse
from collections import defaultdict
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent
P = [(5,9),(10,4),(17,-3),(22,-8),(8,2),(-1,11),(-4,14),(-13,23)]
C, ROOF, SOURCE = 181, 186, 143

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def fixed_edges(center):
    pack = ROOT / "input/caps/bridge-pack-77.jsonl"
    raw = pack.read_bytes()
    assert hashlib.sha1(f"blob {len(raw)}\0".encode()+raw).hexdigest() == "b7c16eed925f4462791a321406c4ed34ad1a07cd"
    original, = [r for r in map(json.loads, raw.decode().splitlines())
                 if r["C"]==77 and r["seed"]==931 and r["remaining"]==9]
    shift = lambda z: z+104 if z>=0 else z
    edges = [(shift(a),shift(b)) for a,b in original["edges"]]
    assert isinstance(center,int) and center>=3 and center%2==1
    edges += [(82,-52),(160,108),(4,56),(-46,87),(110,156),(64,18),
              (center,-2),(center+3,center+1),(center-3,center-1)]
    return edges

def audit(edges):
    assert all(isinstance(x,int) and isinstance(y,int) and x!=y and max(x,y)>=0
               and -52<=min(x,y) and max(x,y)<=ROOF for x,y in edges)
    assert len(edges)==len(set(edges))==len({a for a,b in edges})==len({b for a,b in edges})
    poles = defaultdict(Fraction)
    for a,b in edges:
        if a>=0 and b>=0:
            poles[Fraction(a+b,2)] += Fraction(1,2*(b-a))
        else:
            u,ell,sign = (a,-b,1) if a>=0 else (b,-a,-1)
            assert 0<ell and u+ell<258
            poles[u+ell] += Fraction(sign,2*ell)
            poles[u-ell] -= Fraction(sign,2*ell)
    assert not any(poles.values()), "nonzero rational-function residue"

    threshold = max(ROOF+1,C-min(min(e) for e in P))
    jump = max(abs(a-b) for a,b in P)
    cutoff = threshold+8*jump
    direction = {(C-a)%8:a-b for a,b in P}
    remaining = set(range(8));drifts=[]
    while remaining:
        start=min(remaining);v=start;visited=[]
        while v%8 in remaining:
            remaining.remove(v%8);visited.append(v%8);v+=direction[v%8]
        assert v%8==start and v!=start
        drifts.append({"residues":visited,"drift":v-start})
    # Beyond threshold the graph is periodic. In at most eight steps a residue
    # cycle has nonzero drift; above cutoff the upward drift direction never
    # reaches the boundary. Thus no finite cycle can intersect that region.
    tail = [(C+8*j-a,C+8*j-b)
            for j in range((cutoff-C+max(max(e) for e in P))//8+1)
            for a,b in P if max(C+8*j-a,C+8*j-b)<cutoff]
    graph = edges+tail;succ=dict(graph)
    assert len(graph)==len(succ)==len(set(succ.values())), "collision with frozen tail"
    done=set();cycles=[]
    for start in succ:
        v=start;path={}
        while v in succ and v not in done:
            path[v]=len(path);done.add(v);v=succ[v]
        if v in path:cycles.append(list(path)[path[v]:])
    assert not cycles, "directed cycle"
    missing_out=sorted(set(range(ROOF+1))-set(succ))
    missing_in=sorted(set(range(ROOF+1))-set(succ.values()))
    complete = missing_in==[SOURCE] and len(missing_out)==1 and missing_out[0]!=SOURCE
    # A finite high source-to-sink path cannot acquire any lower vertices.  It
    # therefore cannot yield the required whole path for all large n, even
    # though its ordinary directed graph has no cycle.  The cutoff proof above
    # also applies after adding a virtual sink-to-source edge below the roof.
    upper_source_sink_path = None
    if complete:
        cursor = SOURCE
        word = [cursor]
        while cursor in succ and cursor != missing_out[0]:
            cursor = succ[cursor]
            word.append(cursor)
        if cursor == missing_out[0]:
            upper_source_sink_path = word
    promotable = complete and upper_source_sink_path is None
    return {"complete_high_cap":complete,"missing_out":missing_out,"missing_in":missing_in,
            "promotable_high_cap":promotable,"upper_source_sink_path":upper_source_sink_path,
            "exact_zero_function":True,"acyclic_infinite_tail":True,"cycle_cutoff":cutoff,
            "periodic_drifts":drifts,
            "incoming_low":sorted(-b for a,b in edges if b<0),
            "outgoing_low":sorted(-a for a,b in edges if a<0)}

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("candidate",type=Path)
    parser.add_argument("--low",type=Path)
    parser.add_argument("--out",type=Path,default=ROOT/"promotion")
    args=parser.parse_args()
    source_sha=sha(args.candidate)
    data=json.loads(args.candidate.read_text())
    direct_edges=[tuple(e) for e in data["direct_edges"]]
    assert all(len(e)==2 and all(isinstance(v,int) for v in e) for e in direct_edges)
    for a,b in direct_edges:
        if min(a,b)<0:
            ell=-min(a,b)
            assert ell%2==0 and 0<ell<=38, "outside authenticated direct low domain"
    edges=fixed_edges(data["center"])+direct_edges
    result=audit(edges)
    result.update({"candidate_sha256":source_sha,"promoter_sha256":sha(Path(__file__)),
                   "claimed_score":data.get("score"),"all_n_lean_checked":False,
                   "canonical_accepted":False,"actual_orbit_bases":0})
    dest=args.out/source_sha[:16];dest.mkdir(parents=True,exist_ok=True)
    if result["promotable_high_cap"]:
        high={"C":C,"source":SOURCE,"sink":result["missing_out"][0],"edges":edges}
        (dest/"highcap.json").write_text(json.dumps(high,separators=(",",":"))+"\n")
        if args.low:
            menu=json.loads(args.low.read_text())
            assert sorted(menu["missing_in"])==result["incoming_low"]
            assert sorted(menu["missing_out"])==result["outgoing_low"]
            assert set(menu["phases"])==set(map(str,range(61,69)))
            sys.path.insert(0,str(ROOT/"lower_menu89"))
            from assemble_orbits import choose_orbit, lean_rows
            records=[];missing=[]
            for residue in range(48):
                t,m=61+residue%8,2+residue//8
                row=choose_orbit(high,menu["phases"][str(t)],t,m)
                if row is None:missing.append({"t":t,"m":m,"n":258+residue})
                records.append(row)
            result["actual_orbit_bases"]=48-len(missing)
            result["missing_bases"]=missing
            result["low_menu_sha256"]=sha(args.low)
            if not missing:
                (dest/"orbits.json").write_text(json.dumps(records,separators=(",",":"))+"\n")
                (dest/"Generated48.lean").write_text(lean_rows(258,records))
                result["generated_lean_sha256"]=sha(dest/"Generated48.lean")
    (dest/"receipt.json").write_text(json.dumps(result,indent=2)+"\n")
    print(json.dumps(result),flush=True)
    return 0 if result["promotable_high_cap"] else 2

if __name__=="__main__":
    raise SystemExit(main())
