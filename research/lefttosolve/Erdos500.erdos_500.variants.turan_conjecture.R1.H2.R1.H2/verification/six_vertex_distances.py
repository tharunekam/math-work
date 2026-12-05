"""Independent six-vertex census and exact Hamming distance to cleanliness.

A clean 3-graph has neither one nor four edges on any four vertices. Replace
each vertex i by a nonempty class of size s_i and include every crossing
triple above a base edge. Four distinct labels reproduce the base pattern.
Four vertices with three distinct labels span zero or two edges, and those
with at most two labels span zero. Thus blowing up preserves tetrahedron-
freeness of a host and cleanliness of a repair.

The optimal blowup edit count equals the minimum weighted edit count on the
base, with triple ijk weighted by s_i*s_j*s_k. Blowing up a minimum-weight
clean repair attains that cost. Conversely, take any clean repair of the
blowup and choose one vertex uniformly and independently from each class.
Its restriction is clean. The expected weighted edit count on this random
transversal equals the number of edited crossing triples, since each triple
above ijk is selected with probability 1/(s_i*s_j*s_k).

For the 12-edge witness below, six classes of size m give m**4 single-edge
four-sets and optimal edit count 2*m**3. Dividing by choose(6*m,4) and
choose(6*m,3) gives respective limits 1/54 and 1/18. More generally give
labels 0,2,3,5 size q and labels 1,4 size M >= q. Each clean transversal
must edit an inner triple to repair 0235. It must also edit an outer triple:
for every inner flip, its listed obstruction contains only that inner triple
of 0235. Their combined minimum weight is q**3 + q**2*M, attained by the
two listed deletions. The count of single-edge four-sets is exactly q**4.
For growing common multiples of fixed class sizes, followed by q/M tending
to zero, the forbidden fraction divided by the squared edit fraction tends
to 8/3, since before the second limit it equals
(2/3)*(4*q + 2*M)**2/(q + M)**2.

In particular any removal modulus delta(eta), for all sufficiently large
orders with both densities normalized by binomial coefficients, satisfies
limsup_{eta -> 0+} delta(eta)/eta**2 <= 8/3. For fixed small eta, choose a
rational r=q/M whose limiting edit fraction E(r)=6*r**2*(1+r)/(2+4*r)**3
exceeds eta. Scaling both classes by arbitrary common multiples exceeds any
required N(eta). If delta(eta) exceeded B(r)=24*r**4/(2+4*r)**4, large
multiples would violate the claimed modulus. Thus delta(eta) <= B(r).
Near zero E is continuous and strictly increasing. Let r approach the
threshold E(r)=eta from above, then use the preceding limit as eta tends
to zero.
"""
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
    inner = set('0235')
    assert all(set(q) & inner == set(e) for e, blocks in toggles.items() for q in blocks)
    repaired = witness ^ edge_bit('234') ^ edge_bit('235')
    assert not obstructions(repaired)
    clean_diffs = [witness ^ graph for graph in range(total)
                   if not ones[graph] and not tetra[graph]]
    direct_distance = min(diff.bit_count() for diff in clean_diffs)
    assert direct_distance == dist[witness] == 2
    heavy = {1, 4}
    weight_groups = [sum(index[t] for t in triples if len(heavy.intersection(t)) == j)
                     for j in range(3)]
    weighted_checks = []
    for q, big in [(1, 1), (1, 3), (2, 5), (3, 8), (7, 1000)]:
        weights = [q**3, q**2 * big, q * big**2]
        optimum = min(sum((diff & mask).bit_count() * w
                          for mask, w in zip(weight_groups, weights)) for diff in clean_diffs)
        assert optimum == q**3 + q**2 * big
        weighted_checks.append([q, big, optimum])

    # Check the compact Lean certificate for all changes supported on the
    # exceptional quartet. Each variant names one rejecting quartet.
    for choice in range(16):
        changes = [e for i, e in enumerate(toggles) if choice & (1 << i)]
        graph = witness ^ sum(edge_bit(e) for e in changes)
        certificate = next(iter(toggles[changes[0]])) if changes else '0235'
        assert certificate in obstructions(graph)

    # Construct two actual unequal blowups by enumerating vertex triples and
    # four-sets, independently of the transversal argument and its formula.
    blowup_checks = []
    for q, big in [(1, 3), (2, 3)]:
        labels = [i for i in vertices for _ in range(big if i in heavy else q)]
        host = range(len(labels))
        def expand(mask):
            return {t for t in itertools.combinations(host, 3)
                    if mask & index.get(tuple(labels[v] for v in t), 0)}
        base_edges, repaired_edges = expand(witness), expand(repaired)
        def pattern_counts(edges):
            return Counter(sum(t in edges for t in itertools.combinations(s, 3))
                           for s in itertools.combinations(host, 4))
        host_patterns, repair_patterns = pattern_counts(base_edges), pattern_counts(repaired_edges)
        cost = len(base_edges ^ repaired_edges)
        assert host_patterns[1] == q**4 and host_patterns[4] == 0
        assert repair_patterns[1] == repair_patterns[4] == 0 and cost == q**3 + q**2 * big
        blowup_checks.append([q, big, len(labels), host_patterns[1], cost])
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
                'minimum_edits_by_direct_comparison':direct_distance,
                'weighted_minimum_edits_q_M_edits':weighted_checks,
                'rejected_outer_fixed_base_graphs':16,
                'explicit_blowups_q_M_n_bad_edits':blowup_checks},
            'script_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
    dest=Path(__file__).with_suffix('.json');raw=(json.dumps(report,sort_keys=True,indent=2)+'\n').encode();dest.write_bytes(raw)
    print('graphs',total,'tetra-free',report['tetrahedron_free_count'],'clean',all_hist[0],
          'dist',dict(sorted(all_hist.items())),'sha256',hashlib.sha256(raw).hexdigest())

if __name__=='__main__':main()
