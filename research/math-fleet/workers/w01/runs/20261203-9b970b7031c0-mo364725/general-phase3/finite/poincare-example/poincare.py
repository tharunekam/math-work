"""Verify a punctured published sphere, complete its graph, and certify its residual basis."""
from collections import defaultdict,deque
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import argparse,json,random
from perfect_seeds import closure
from intersection import intersection
from verify_example import signed_minor,determinant

def facets(t):
    return [t[:i]+t[i+1:] for i in range(len(t))]

def main(source,seed,out):
    data=source.read_bytes()
    assert sha256(data).hexdigest()=='7750fee037ffdf36ebb07b7c7387c39ed1b43fe6ecbd8a5ed6fdda06106ec7ae'
    source_data=json.loads(data)
    V=tuple(source_data['vertices']); m=len(V)
    original=sorted(map(tuple,source_data['facets']))
    tri=sorted({s for t in original for s in facets(t)})
    edges=sorted({e for s in tri for e in facets(s)})
    inc=defaultdict(list)
    for t in original:
        for s in facets(t):inc[s].append(t)
    assert (m,len(edges),len(tri),len(original))==(16,106,180,90) and all(len(z)==2 for z in inc.values())
    hole=original[0]
    top=[t for t in original if t!=hole]
    # A spanning tree of the dual graph with its root column removed.
    seen={hole};q=deque([hole]);dualrows=[]
    while q:
        t=q.popleft()
        for s in facets(t):
            u=next(x for x in inc[s] if x!=t)
            if u not in seen:seen.add(u);dualrows.append(s);q.append(u)
    assert len(seen)==len(original)
    d3=determinant(signed_minor(dualrows,top));assert abs(d3)==1
    # Delete a graph spanning tree to obtain cycle coordinates in degree one.
    seen={V[0]};q=deque(seen);tree=set()
    while q:
        i=q.popleft()
        for e in edges:
            if i not in e:continue
            j=next(x for x in e if x!=i)
            if j not in seen:seen.add(j);q.append(j);tree.add(e)
    assert seen==set(V)
    d2=determinant(signed_minor(sorted(set(edges)-tree),sorted(set(tri)-set(dualrows))));assert abs(d2)==1

    rng=random.Random(seed)
    allE=set(combinations(V,2)); presentE=set(edges);present=set(tri);edge_pairs=[]
    while presentE!=allE:
        choices=[(e,tuple(sorted((*e,v)))) for e in sorted(allE-presentE) for v in V if v not in e
                 and all(tuple(sorted((x,v))) in presentE for x in e)]
        e,t=rng.choice(choices)
        assert t not in present
        presentE.add(e);present.add(t);edge_pairs.append([e,t])
    triangles=list(combinations(V,3));tetra=list(combinations(V,4));ix={t:i for i,t in enumerate(triangles)}
    ridges=[[ix[t] for t in facets(s)] for s in tetra]
    steps,missing=closure(triangles,ridges,[ix[t] for t in present],rng)
    assert missing
    mat=signed_minor([triangles[i] for i in missing],tetra)
    result=intersection(mat)
    det=None
    if result['cut'] is None:
        det=determinant(mat[:,result['basis']]);assert det%2 and det%3
    rec={'source_file_sha256':sha256(data).hexdigest(),'source_git_blob':source_data['source_git_blob'],'vertices':V,
        'puncture':hole,'present_original_tetrahedra':top,'original_graph_tree':sorted(tree),'original_dual_graph_tree_rows':dualrows,
        'original_signed_chord_triangle_determinant':d2,'original_signed_dual_tree_determinant':d3,
        'seed':seed,'edge_and_triangle_pairs':edge_pairs,'triangles_and_tetrahedra':'lexicographically indexed among all subsets of vertices',
        'triangle_tetrahedron_steps_as_tet_then_triangle_indices':steps,'missing_triangle_indices':missing,'rank':len(missing),
        'input_face_counts':[m,len(presentE),len(triangles)-len(missing),len(top)+len(steps)],'matroid_intersection':result,
        'signed_determinant_common_basis':det}
    out.write_text(json.dumps(rec,separators=(',',':'))+'\n')
    print(json.dumps({k:rec[k] for k in ('puncture','original_signed_chord_triangle_determinant','original_signed_dual_tree_determinant','input_face_counts','rank','signed_determinant_common_basis')}))
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('output',type=Path);p.add_argument('--seed',type=int,default=364725)
    a=p.parse_args();main(a.source,a.seed,a.output)
