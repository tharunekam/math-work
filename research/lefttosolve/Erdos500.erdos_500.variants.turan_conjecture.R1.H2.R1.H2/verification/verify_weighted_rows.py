"""Check the Lean mask/weight tables against unordered triples, including every choice of each light row."""
import argparse
from collections import Counter
from hashlib import sha256
from itertools import combinations,product
from math import prod
from pathlib import Path
import json
import re
import sys

HERE = Path(__file__).resolve().parent

def table(text, name):
    return tuple(map(int,re.search(r'^def '+name+r'\b[^\n]+!\[([^]]+)\]',text,re.M)[1].split(',')))

def main(lean_dir, reference_dir):
    sys.path.insert(0, str(reference_dir.resolve()))
    from anchored_obstruction import EDGES, HEAVY, LIGHT, QUARTETS, edge_count
    source_dir = lean_dir.resolve()
    source=(source_dir/'W390BoundaryRows.lean').read_text(); masks=table(source,'baseline'); sizes=table(source,'baseSize'); weights=table(source,'pairWeight')
    pairs=list(combinations(HEAVY,2)); ps=re.search(r'^def pairs\b[^\n]+ := \[(.+)\]$',source,re.M)[1]
    assert pairs==[(int(a),int(b)) for a,b in re.findall(r'\((\d+),(\d+)\)', ps)]
    assert weights==tuple(sizes[a]*sizes[b] for a,b in pairs)
    admissible=[]; trials=0; unrestricted=0; below=0
    for a in LIGHT:
        coords=[(a,b,c) for b,c in pairs]; original=EDGES&set(coords)
        choices=[]
        for mask in range(1024):
            actual={t for j,t in enumerate(coords) if (mask>>j)&1}; graph=(EDGES-set(coords))|actual
            direct=sum(prod(sizes[v] for v in f) for f in EDGES^graph if len(set(f)&set(HEAVY))==2)
            encoded=sum(sizes[a]*w for j,w in enumerate(weights) if ((mask^masks[a])>>j)&1)
            assert direct==encoded; trials+=1
            if all(edge_count(graph,(a,*q)) in (0,2,3) for q in combinations(HEAVY,3)):
                unrestricted+=1
                if direct<122974560:choices.append((mask,direct));below+=1
        admissible.append(choices)
    accepted=sorted(tuple(x for x,_ in row) for row in product(*admissible) if sum(n for _,n in row)<122974560)
    proof=(source_dir/'W390BoundaryProfiles.lean').read_text();profile=proof.split('abbrev ShortProfile',1)[1].split('theorem short_profile',1)[0];written=[tuple(map(int,row)) for row in re.findall(r'\(a = (\d+) ∧ b = (\d+) ∧ c = (\d+) ∧ d = (\d+)\)',profile)];assert accepted==written
    graph=(EDGES-{(1,3,4),(2,3,4),(3,4,5)})|{(0,2,3),(3,4,6),(3,4,7)}; counts=Counter(edge_count(graph,q) for q in QUARTETS)
    exact=[sum(prod(sizes[v] for v in f) for f in EDGES^graph if len(set(f)&set(HEAVY))==j) for j in range(4)]
    assert len(graph)==45 and 1 not in counts and 4 not in counts and exact==[420681960,353551860,122974560,0]
    print(json.dumps({'bit_weight_comparisons':trials,'legal_rows_before_cost_filter':unrestricted,'subthreshold_rows_per_light':list(map(len,admissible)),'subthreshold_global_combinations':len(accepted),'minimizer_edge_count':len(graph),'minimizer_quartets_by_edge_count':dict(sorted(counts.items())),'minimizer_weight_by_heavy_vertices':exact,'sha256':{name:sha256((source_dir/name).read_bytes()).hexdigest() for name in ['W390BoundaryRows.lean','W390BoundaryProfiles.lean','W390BoundaryNoExtension.lean','W390WeightedBoundary.lean','W390WeightedMinimum.lean']}},indent=2,sort_keys=True))

if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lean-dir', type=Path, default=HERE.parent)
    parser.add_argument('--reference-dir', type=Path, default=HERE,
                        help='Directory containing anchored_obstruction.py')
    args = parser.parse_args()
    main(args.lean_dir, args.reference_dir)
