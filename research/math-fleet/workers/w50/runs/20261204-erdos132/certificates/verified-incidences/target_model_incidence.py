"""Compare every terminal label with induced six-site restrictions of the four final models."""
import argparse
from collections import Counter
import hashlib
from itertools import combinations, permutations
import json
import lzma
from pathlib import Path


def normalized(colours):
    index={}
    labels=tuple(index.setdefault(c,len(index)) for c in colours)
    return labels,tuple(index)


def word(root, sites, small_order, large_order):
    remaining_small=[c for c in range(4) if c not in small_order]
    remaining_large=[c for c in range(4) if c not in large_order]
    palette=dict(zip(small_order+tuple(remaining_small),large_order+tuple(remaining_large)))
    return root+sum(x << (16+4*i) for i,x in enumerate(sites))+sum(palette[i] << (52+2*i) for i in range(4))


def compare(folder):
    entries={int(i):(int(n),tuple(map(int,code))) for i,_,n,code in map(str.split,(folder/'models.tsv').read_text().splitlines())}
    excluded={int(row['id']) for row in json.loads((folder/'reduced-obstructions-256.json').read_text())}
    roots={i:normalized(code) for i,(n,code) in entries.items() if n==6 and i not in excluded}
    targets={i:c for i,(n,c) in entries.items() if n==9 and i not in excluded}
    per_root={i:set() for i in roots}
    witness_count=0
    with lzma.open(folder/'triangle-witnesses.xz','rt') as data:
        for line in data:
            i,*rest=map(int,line.split())
            target=(rest[-1]%65536)%5525
            if target not in excluded:
                if target not in targets:
                    raise ValueError(f'Root {i} refers to unexpected target {target}')
                per_root[i].add(target)
            witness_count+=1
    mapping={i:{} for i in roots}
    edges=tuple(combinations(range(6),2))
    for target,code in targets.items():
        table=[[0]*9 for _ in range(9)]
        for (a,b),c in zip(combinations(range(9),2),code):
            table[a][b]=table[b][a]=c
        patterns={}
        for order in permutations(range(9),6):
            signature,palette=normalized(table[order[a]][order[b]] for a,b in edges)
            if signature not in patterns:
                patterns[signature]=(order,palette)
        for root,(signature,small_palette) in roots.items():
            if signature in patterns:
                order,large_palette=patterns[signature]
                encoded=word(root,order,small_palette,large_palette)
                for k,(a,b) in enumerate(edges):
                    if ((encoded>>(52+2*entries[root][1][k]))%4 != table[order[a]][order[b]]):
                        raise ValueError('edge or encoding mismatch')
                mapping[root][target]=encoded
    if any(set(mapping[i])!=per_root[i] for i in roots):
        raise ValueError('The terminal labels and independent induced-subgraph search disagree')
    return mapping,witness_count


def emit(folder, output):
    output.mkdir(exist_ok=True,parents=True)
    maps,terminals=compare(folder)
    rows=[(r,t,w) for r,ts in maps.items() for t,w in ts.items()]
    nonempty={r:sorted(ts) for r,ts in maps.items() if ts}
    grouped=Counter(tuple(sorted(ts)) for ts in maps.values())
    counts={','.join(map(str,ts)) if ts else 'empty':c for ts,c in sorted(grouped.items())}
    record={'catalogue':'models.tsv','catalogue_sha256':hashlib.sha256((folder/'models.tsv').read_bytes()).hexdigest(),
            'terminal_sha256':hashlib.sha256((folder/'triangle-witnesses.xz').read_bytes()).hexdigest(),
            'all_eligible_roots':len(maps),'all_terminal_words':terminals,'incidences':len(rows),
            'targets_per_root':nonempty,'distribution':counts,'induced_witnesses':rows}
    (output/'six-nine-model-incidence.json').write_text(json.dumps(record,indent=2)+'\n')
    lines=['module','public import CoverageCatalogue','public section',
           'namespace Erdos132.Coverage.TargetCatalogue','open Erdos132.Coverage.Catalogue',
           '@[expose] def candidates (r : Id) : List Id :=','  match r.val with']
    for r,ts in nonempty.items():
        lines.append(f'  | {r} => ['+', '.join(map(str,ts))+']')
    lines+=['  | _ => []','end Erdos132.Coverage.TargetCatalogue']
    (output/'TargetCatalogue.lean').write_text('\n'.join(lines)+'\n')
    lines=['module','public import TargetCatalogue','public import CoverageCore','public section',
           'namespace Erdos132.Coverage.TargetCatalogue','open Erdos132.Coverage.Catalogue',
           'set_option maxHeartbeats 0','set_option maxRecDepth 32768']
    for r,t,w in rows:
        lines.append(f'theorem edge{r}_{t} : Valid 6 9 (by decide) (codes ({r} : Id)) (codes ({t} : Id)) {w} := by decide')
    lines+=['end Erdos132.Coverage.TargetCatalogue']
    lines +=[f'#print axioms Erdos132.Coverage.TargetCatalogue.edge{r}_{t}' for r,t,w in rows]
    (output/'TargetIncidences.lean').write_text('\n'.join(lines)+'\n')
    print(len(maps),'roots,',terminals,'terminal words,',len(rows),'positive graph incidences,',counts)


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('output',type=Path)
    args=p.parse_args()
    emit(Path(__file__).resolve().parent,args.output)
