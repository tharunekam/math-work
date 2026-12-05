"""Direct subset enumeration at q=8 and path validation without importing the search."""
from itertools import combinations
from math import gcd
from pathlib import Path
import json


def sidon(values):
    return len(values)==len(set(values)) and len({a+b for i,a in enumerate(values) for b in values[i:]})==len(values)*(len(values)+1)//2


def verify(root):
    cert=json.loads((root/'slide-8.json').read_text())
    p=cert['parent'];m=cert['modulus']
    crops=set()
    for u in range(1,m):
        if gcd(u,m)!=1:continue
        for first in p:
            r=tuple(sorted((u*v-u*first)%m for v in p))
            crops.add(min(r,tuple(r[-1]-x for x in reversed(r))))
    assert len(crops)==24 and min(r[-1] for r in crops)==37
    best=37;tried=0
    for r in crops:
        for mask in range(1,1<<(len(r)-1),2):
            a=[x for i,x in enumerate(r) if not(mask>>i&1)]
            b=[x for i,x in enumerate(r) if mask>>i&1]
            for t in range(1,2*m+1):
                s=a+[x+t for x in b]
                if max(s)-min(s)>36:continue
                tried+=1
                if sidon(s):best=min(best,max(s)-min(s))
    assert best==cert['best_two_piece_span']==36
    rec=json.loads((root/'order8-graph.json').read_text())
    for row in rec['records']:
        if row['min_cap'] is None:continue
        path=row['certificate']['rulers'];assert tuple(path[0]) in crops or tuple(path[0][-1]-x for x in reversed(path[0])) in crops
        assert path[-1][-1]==34 and all(sidon(p) for p in path)
        for ruler in path[1:]:assert ruler[-1]<=row['min_cap']
        for i,(before,after) in enumerate(row['certificate']['pieces_before_after']):
            for j,pair in enumerate([before,after]):
                assert sorted(pair[0]+pair[1])==path[i+j] and min(map(len,pair))>=row['min_piece']
            for a,b in zip(before,after):
                assert [v-a[0] for v in a]==[v-b[0] for v in b]
    assert sidon(rec['known_example'])
    return dict(affine_crops=len(crops),exact_single_slide_min=best,direct_candidates_of_span_at_most_36=tried,graph_paths_verified=3,global_34_example=rec['known_example'])

if __name__=='__main__':
    root=Path(__file__).parent
    out=verify(root);(root/'independent-receipt.json').write_text(json.dumps(out,indent=2)+'\n');print(out)
