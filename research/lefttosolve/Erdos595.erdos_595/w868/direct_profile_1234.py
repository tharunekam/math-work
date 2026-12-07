"""Produce graph-native clauses for an 11-vertex neighborhood profile.

Vertex 0 has exactly one neighbor in each of the four independent color
classes (1,2,3,4). Every vertex has degree at least four. The graph has no K4
and every displayed four-coloring must have a monochromatic edge.
"""
import argparse
import gzip
import hashlib
import json
from itertools import combinations, permutations, product
from pathlib import Path

CASE = 'n11-1x1-2x1-3x1-4x1'
PILOT_MAPS = ('01102223333', '02112003333', '03112223000', '10212223333', '10212113333', '10222113333', '10312223113', '10312223111', '10332223111', '23001101222', '23001131222', '02301113222', '20301113222', '23001331222', '20121331220', '30131302222', '20131221300')
CLASSES = ((1,), (2,3), (4,5,6), (7,8,9,10))


def clauses_and_reasons(maps):
    edges = list(combinations(range(11), 2))
    number = {e: i+1 for i,e in enumerate(edges)}
    fixed = {(0,v): any(v == c[0] for c in CLASSES) for v in range(1,11)}
    for c in CLASSES:
        fixed.update((e,False) for e in combinations(c,2))
    rows = {}
    for v in range(11):
        present = sum(value for e,value in fixed.items() if v in e)
        free = [e for e in edges if v in e and e not in fixed]
        need = 4-present
        if need <= 0:continue
        for chosen in combinations(free,len(free)-need+1):
            clause=tuple(number[e] for e in chosen)
            rows.setdefault(clause,{'degree_vertex':v,'free_neighbors':[e[1] if e[0]==v else e[0] for e in chosen]})
    for q in combinations(range(11),4):
        el=list(combinations(q,2))
        if any(fixed.get(e) is False for e in el):continue
        clause=tuple(-number[e] for e in el if e not in fixed)
        rows.setdefault(clause,{'not_clique':q})
    # Stabilize the maps under all permutations fixing the marked representatives.
    permutations_by_class=[list(permutations(c[1:])) for c in CLASSES]
    for image in product(*permutations_by_class):
        perm=list(range(11))
        for c,new in zip(CLASSES,image):
            for i,j in zip(c[1:],new):perm[i]=j
        for original in maps:
            word=''.join(original[perm[v]] for v in range(11))
            if any(val and word[i]==word[j] for (i,j),val in fixed.items()):continue
            clause=tuple(number[i,j] for i,j in edges if (i,j) not in fixed and word[i]==word[j])
            rows.setdefault(clause,{'four_coloring':word})
    return rows


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output',type=Path)
    parser.add_argument('--maps',type=Path,default=Path(__file__).with_name('critical-lower-maps.json.gz'))
    parser.add_argument('--leaf-inventory',type=Path)
    parser.add_argument('--all-registered-maps',action='store_true')
    args=parser.parse_args()
    if args.leaf_inventory is not None:
        selected=json.loads(args.leaf_inventory.read_text())
        if selected['case']!=CASE:raise ValueError('unexpected leaf case')
        maps=[r['vertex_color_map'] for r in selected['leaves'] if r['kind']=='color_map']
    elif args.all_registered_maps:
        with gzip.open(args.maps,'rt') as f:maps=json.load(f)[CASE]
    else:
        maps=PILOT_MAPS
    rows=clauses_and_reasons(maps)
    args.output.mkdir(parents=True,exist_ok=True)
    data=(f'p cnf 55 {len(rows)}\n'+''.join(' '.join(map(str,r))+' 0\n' for r in rows)).encode()
    out=args.output/'profile-1234-direct.cnf';out.write_bytes(data)
    record={'case':CASE,'classes':CLASSES,'representatives':[c[0] for c in CLASSES],'minimum_degree':4,'base_map_count':len(maps),
            'dimacs_sha256':hashlib.sha256(data).hexdigest(),'variables':55,'edge_numbering':'one-based lexicographic unordered vertex pairs',
            'rows':[{'literals':xs,**info} for xs,info in rows.items()]}
    (args.output/'profile-1234-direct.json').write_text(json.dumps(record,separators=(',',':'))+'\n')
    print(out,len(rows),record['dimacs_sha256'])


if __name__=='__main__':
    main()
