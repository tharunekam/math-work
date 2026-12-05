"""Independent six-vertex graph census and exact Hamming distance to cleanliness."""
import hashlib
import itertools
import json
from collections import Counter
from pathlib import Path


def main():
    vertices=range(6)
    triples=list(itertools.combinations(vertices,3))
    index={t:1<<i for i,t in enumerate(triples)}
    faces=[sum(index[t] for t in itertools.combinations(q,3)) for q in itertools.combinations(vertices,4)]
    total=1<<len(triples)
    ones=bytearray(total)
    tetra=bytearray(total)
    dist=bytearray(total)
    for g in range(total):
        counts=[(g&f).bit_count() for f in faces]
        ones[g]=counts.count(1)
        tetra[g]=counts.count(4)
        dist[g]=21 if (ones[g] or tetra[g]) else 0
    # Tensor product of the min-plus two-point distance transform. After a bit
    # is processed, it can be flipped freely when finding a nearest clean graph.
    for j in range(len(triples)):
        bit=1<<j
        for root in range(0,total,bit*2):
            for lo in range(root,root+bit):
                hi=lo+bit
                a,b=dist[lo],dist[hi]
                if a+1<b:dist[hi]=a+1
                elif b+1<a:dist[lo]=b+1
    all_hist=Counter(dist)
    assert total==sum(all_hist.values()) and max(dist)<=len(triples)
    joint=Counter((ones[g],dist[g]) for g in range(total) if not tetra[g])
    # Under the registered tetrahedron-free hypothesis, take the worst optimal
    # repair over hosts with at most the specified number of single-edge four-sets.
    frontier = []
    worst = -1
    for cap in range(len(faces) + 1):
        required = max(d for (b, d) in joint if b <= cap)
        if required > worst:
            frontier.append([cap, required])
            worst = required
    assert frontier == [[0, 0], [1, 2], [2, 3], [4, 4], [9, 5]]
    assert joint[1, 1] == 20160 and joint[1, 2] == 1440

    # Each possible single edit of the unique bad quartet produces a new
    # obstruction. A second deletion suffices, as confirmed against every
    # clean mask directly, independently of the distance transform.
    named_edges = '012 013 024 124 034 134 234 015 125 135 235 045'.split()
    def edge_bit(name):
        return index[tuple(map(int, name))]

    quartets = [''.join(map(str, q)) for q in itertools.combinations(vertices, 4)]
    def obstructions(graph):
        return {q: count for q, face in zip(quartets, faces)
                if (count := (graph & face).bit_count()) in (1, 4)}

    witness = sum(edge_bit(e) for e in named_edges)
    toggles = {'023': {'0234': 4}, '025': {'0125': 4},
               '035': {'0135': 4}, '235': {'2345': 1}}
    assert obstructions(witness) == {'0235': 1}
    assert all(obstructions(witness ^ edge_bit(e)) == expected
               for e, expected in toggles.items())
    repaired = witness ^ edge_bit('234') ^ edge_bit('235')
    assert not obstructions(repaired)
    direct_distance = min((witness ^ graph).bit_count() for graph in range(total)
                          if not ones[graph] and not tetra[graph])
    assert direct_distance == dist[witness] == 2
    # Independently certify the computed distance function: each positive
    # vertex has a neighbor of distance one less, and it is 1-Lipschitz.
    for g in range(total):
        d=dist[g]
        assert (d==0)==(ones[g]==0 and tetra[g]==0)
        best=min(dist[g^(1<<i)] for i in range(len(triples)))
        assert (d==0 or best+1==d) and best+1>=d
    report={'vertices':6,'graph_count':total,'tetrahedron_free_count':sum(joint.values()),
            'clean_count':all_hist[0],'minimum_clean_edit_distance_histogram':dict(sorted(all_hist.items())),
            'tetrahedron_free_ones_vs_minimum_edit_distance':[[a,b,n] for (a,b),n in sorted(joint.items())],
            'worst_optimal_edits_at_most_b_single_four_sets':frontier,
            'one_bad_four_set_witness':{'edges':named_edges,'unique_bad_quartet':'0235',
                'single_edit_obstructions':toggles,'optimal_deletions':['234','235'],
                'minimum_edits_by_direct_comparison':direct_distance},
            'script_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
    dest=Path(__file__).with_suffix('.json');raw=(json.dumps(report,sort_keys=True,indent=2)+'\n').encode();dest.write_bytes(raw)
    print('graphs',total,'tetra-free',report['tetrahedron_free_count'],'clean',all_hist[0],
          'dist',dict(sorted(all_hist.items())),'sha256',hashlib.sha256(raw).hexdigest())

if __name__=='__main__':main()
