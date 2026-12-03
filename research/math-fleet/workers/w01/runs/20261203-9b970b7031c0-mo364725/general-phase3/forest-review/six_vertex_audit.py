"""Finite independent equality-case checks on six named vertices, no assumptions about labels."""
from collections import Counter
from itertools import combinations
import json

V=frozenset(range(6))
edges=list(combinations(sorted(V),2))
triangles=list(combinations(sorted(V),3))
tetrahedra=list(combinations(sorted(V),4))
edge_bits={edge:1<<i for i,edge in enumerate(edges)}
tri_bits={tri:1<<i for i,tri in enumerate(triangles)}
tet_index={t:i for i,t in enumerate(tetrahedra)}

def complement(s):
    return tuple(sorted(V-set(s)))

def mask(t, table):
    return sum(table[x] for x in combinations(t,len(t)-1))

def rank2(columns):
    base={}
    for x in columns:
        while x:
            p=x.bit_length()-1
            if p not in base:
                base[p]=x
                break
            x ^= base[p]
    return len(base)

edge_faces=[mask(t,edge_bits) for t in triangles]
tetra_faces=[mask(t,tri_bits) for t in tetrahedra]
degrees={i:{k for k,t in enumerate(triangles) if set(e)<=set(t)} for i,e in enumerate(edges)}
tree_list=[]
for tree_edges in combinations(edges,5):
    near={v:set() for v in V}
    for x,y in tree_edges:
        near[x].add(y)
        near[y].add(x)
    reached={0}
    for _ in range(5):
        reached|=set().union(*(near[v] for v in reached))
    connected=reached==V
    omitted={complement(e) for e in tree_edges}
    present=[t for t in tetrahedra if t not in omitted]
    independent=rank2(tetra_faces[tet_index[t]] for t in present)==10
    assert independent==connected
    if connected:
        tree_list.append((frozenset(tree_edges),present))
assert len(tree_list)==1296
designs=0
triples_checked=0
uncovered=Counter()
embeddings=Counter()
for choices in combinations(range(20),10):
    candidate=set(choices)
    if any(len(idx & candidate)!=2 for idx in degrees.values()):
        continue
    designs+=1
    cols=[edge_faces[i] for i in choices]
    ctri={triangles[i] for i in choices}
    not_faces=set(triangles)-ctri
    assert rank2(cols)==9
    for t in not_faces:
        assert rank2([*cols,mask(t,edge_bits)])==10
        triples_checked+=1
    D={complement(t) for t in not_faces}
    assert all(sum(set(e)<=set(t) for t in D)==2 for e in edges)
    for tree,present in tree_list:
        independent_triples=[t for t in D if all(e not in tree for e in combinations(t,2))]
        assert independent_triples
        uncovered[len(independent_triples)]+=1
        for t in independent_triples:
            sig=complement(t)
            assert sig in not_faces
            assert sum(set(sig)<=set(f) for f in present)==3
        fitting=all(sum(set(t)<=set(f) for t in ctri)==2 for f in present)
        if fitting:
            embeddings[len(independent_triples)]+=1
print(json.dumps({'labeled_complete_pair_degree_two_ten_triangle_designs':designs,
  'all_five_edge_omission_sets_checked':3003,
  'spanning_trees_of_K6':len(tree_list),'complement_tetrahedron_rank_iff_connected':True,
  'nonfacial_triangles_with_nonzero_mod2_class':triples_checked,
  'design_tree_pairs':sum(uncovered.values()),
  'number_of_H_independent_D_triples_distribution':dict(sorted(uncovered.items())),
  'pairs_satisfying_two_C_faces_per_present_tetrahedron':sum(embeddings.values()),
  'distribution_for_those_pairs':dict(sorted(embeddings.items()))},indent=2))
