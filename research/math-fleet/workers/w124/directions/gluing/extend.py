"""Enumerate every six-block that can be added without changing the given packing."""
import argparse
from collections import Counter
from itertools import combinations
import json
from pathlib import Path

def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m^=b

def extension_rows(blocks):
    used={tuple(sorted(pair)) for block in blocks for pair in combinations(block,2)}
    missing=[p for p in combinations(range(1,67),2) if p not in used]
    neighbors={i:0 for i in range(1,67)}
    for i,j in missing:
        neighbors[i]|=1<<j;neighbors[j]|=1<<i
    cliques=[]
    def visit(prefix,available):
        need=6-len(prefix)
        while available.bit_count()>=need:
            b=available&-available;v=b.bit_length()-1;available^=b
            if need==1:
                cliques.append(tuple(prefix+[v]))
            else:
                visit(prefix+[v], available&neighbors[v])
    visit([],sum(1<<i for i in range(1,67)))
    count=Counter(p for b in cliques for p in combinations(b,2))
    uncovered=[p for p in missing if count[p]==0]
    bad=min(missing,key=lambda p:(neighbors[p[0]]&neighbors[p[1]]).bit_count())
    return dict(missing_pairs=len(missing),legal_next_blocks=cliques,
                missing_pairs_in_no_legal_next_block=len(uncovered),
                minimum_common_neighbors=dict(pair=bad,points=list(bits(neighbors[bad[0]]&neighbors[bad[1]]))))
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('packing',type=Path);p.add_argument('out',type=Path);a=p.parse_args()
    result=extension_rows([list(map(int,l.split())) for l in a.packing.read_text().splitlines()])
    a.out.write_text(json.dumps(result,indent=2)+'\n')
    print(len(result['legal_next_blocks']),result['missing_pairs_in_no_legal_next_block'],result['minimum_common_neighbors'])
