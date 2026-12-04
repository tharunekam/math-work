"""Find joint zero-cost edge subdivisions among actual repeated neutral tiles."""

from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path
import json
from three_gadget import instance
from reconstruct_general import residues


def search(old_edges,O,I):
    old=set(map(tuple,old_edges));by_mid=defaultdict(list)
    for a,b in old:by_mid[a+b].append((a,b))
    shapes=defaultdict(set)
    for edges in by_mid.values():
        for k in range(3,len(edges)+1):
            for es in combinations(edges,k):
                if sum(Q(1,b-a) for a,b in es):continue
                c=min(min(e) for e in es);shape=tuple(sorted((a-c,b-c) for a,b in es));shapes[shape].add(c)
    both=O&I;best=0;record=None;stats=defaultdict(int)
    for shape,centers in shapes.items():
        if len(centers)<3:continue
        stats['repeated_shapes']+=1
        vertices={a for e in shape for a in e}
        for p in range(0,2*max(both)+1):
            pairs=[(c,p-c) for c in centers if c*2!=p and all(v+p-c in both for v in vertices)]
            for n in range(3,len(pairs)+1):
                for group in combinations(pairs,n):
                    if sum(Q(1,d-c) for c,d in group):continue
                    if {c for c,d in group}&{d for c,d in group}:continue
                    stats['neutral_offsets']+=1
                    interior={v+d for c,d in group for v in vertices};carriers={(a+c,b+c) for c,d in group for a,b in shape}
                    if len(interior)!=2*len(shape)*n or interior&{v for e in carriers for v in e}:continue
                    stats['vertex_disjoint_trades']+=1
                    # Remove whole old midpoint groups touching an interior vertex.
                    remove_mids={a+b for a,b in old if a in interior or b in interior}
                    removed={e for m in remove_mids for e in by_mid[m]}
                    if removed&carriers:continue
                    old_keep=old-removed-carriers;repl=set()
                    for c,d in group:
                        for a,b in shape:repl.update([(a+c,a+d),(a+d,b+d),(b+d,b+c)])
                    new=old_keep|repl;gain=len(new)-len(old)
                    if gain>best:
                        assert len(new)==len({a for a,b in new})==len({b for a,b in new}) and not residues(new)
                        best=gain;record={'hh_edges':sorted(new),'gain':gain,'E':shape,'F':group,'removed_groups':sorted(remove_mids)}
    return dict(stats),record

if __name__=='__main__':
    folder=Path(__file__).resolve().parent;meta,_,_=instance(9);r=json.loads((folder.parent/'search/C181-F9-opt.incumbent.json').read_text());O=set(meta['free_out'])-{131};I=set(meta['free_in'])-{143};input_edges=[e for e in r['hh_edges'] if e[0] in O and e[1] in I]
    assert not residues(input_edges);stats,record=search(input_edges,O,I);result={'original_hh':len(input_edges),'stats':stats,'positive_exchange':record};(folder/'F9-trade.json').write_text(json.dumps(result)+'\n');print(result if not record else [len(input_edges),stats,record['gain']]);
