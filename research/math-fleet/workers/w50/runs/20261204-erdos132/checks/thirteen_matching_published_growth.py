"""Independently recheck the critical thirteen-site case with the publication's point-growth code."""
from collections import Counter, defaultdict
from itertools import combinations
from pathlib import Path
import argparse
import json
import sys

def small_matching(pat):
    edges = defaultdict(list)
    for pair,colour in zip(combinations(range(9),2),pat,strict=True):
        edges[colour].append(pair)
    return any(len(cls)<=2 and len(set(v for pair in cls for v in pair))==2*len(cls)
               for cls in edges.values())

def verify(root):
    sys.path[:0]=[str(root),str(root/"fifteen")]
    import fewdist
    import fifteen
    patterns=fifteen.load_L9()
    solutions=fifteen.solve_all(patterns,root/"fifteen/solutions9.json")
    rows=[]
    accepted=0
    examples=[]
    for i,p in enumerate(patterns):
        if not small_matching(p):
            continue
        if solutions[i] is None:
            raise ValueError("unexpected flexible nine-site core")
        for j,sol in enumerate(solutions[i]):
            core=fewdist.place(p,sol.lengths)
            old=core.distances()
            cand, combinations4=fifteen.completions(core,7-len(old),need=4)
            cross=[tuple(core.d2(y,z) for z in core.points) for y in cand]
            classified=0
            for ids in combinations4:
                extended=core.with_points(cand[q] for q in ids)
                freq=Counter(core.d2(a,b) for a,b in combinations(extended.points,2))
                if len(freq)!=7:
                    continue
                for colour in freq.keys()-old:
                    if freq[colour]!=4:
                        continue
                    legacy=[[z for z,d in enumerate(cross[q]) if d==colour] for q in ids]
                    if any(len(r)!=1 for r in legacy) or len({r[0] for r in legacy})!=4:
                        continue
                    classified+=1
                    if sorted(freq.values())==[4,4,14,14,14,14,14]:
                        examples.append([i,j,list(ids)])
            accepted+=classified
            rows.append({"pattern":i,"solution":j,"completions":len(combinations4),"distinguished_matchings":classified})
    return {"selected_patterns":sum(small_matching(p) for p in patterns),"orbits":len(rows),
            "distinguished_matchings":accepted,"critical_witnesses":examples,"rows":rows}

if __name__=="__main__":
    parse=argparse.ArgumentParser(description=__doc__)
    parse.add_argument("root",type=Path)
    parse.add_argument("output",type=Path)
    args=parse.parse_args()
    data=verify(args.root.resolve())
    args.output.write_text(json.dumps(data,indent=2)+"\n")
    print({k:v for k,v in data.items() if k!="rows"},flush=True)
