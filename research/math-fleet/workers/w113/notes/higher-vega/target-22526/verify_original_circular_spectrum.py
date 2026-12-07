"""Verify the exact circular chromatic spectrum and finite positive and negative witnesses on Vega16."""
from pathlib import Path
from fractions import Fraction as Q
from collections import Counter
from hashlib import sha256
from math import gcd
import json
import argparse
from verify_full_face_collar import read, indices, ORIGINAL_SHA
from verify_original_circular_domains import find_hom, induces_isomorphism
from verify_practical_andrasfai_collars import fold, check_edge_images

BASE = Path(__file__).resolve().parent
ALL = frozenset(range(65536))


def downset(masks):
    result={0}
    for m in masks:
        sub=m
        while sub:
            result.add(sub)
            sub=(sub-1)&m
    return result


def upset(masks):
    return {65535 ^ m for m in downset([65535 ^ x for x in masks])}


def proper_orientations(mask,A,k):
    sites=sorted(indices(mask),key=lambda v:(-(A[v]&mask).bit_count(),v))
    colors=[0]*k
    counts=[0,0]
    def visit(z):
        if z==len(sites):
            counts[0]+=1
            left=mask
            while left:
                last=left
                for c in range(k):
                    for u in indices(left&colors[c]):
                        if not left&colors[(c-1)%k]&A[u]:
                            left ^= 1<<u
                if left==last:
                    return
            counts[1]+=1
            return
        i=sites[z]
        for c in (range(k) if z else (0,)):
            if not colors[c]&A[i]:
                colors[c]^=1<<i
                visit(z+1)
                colors[c]^=1<<i
    visit(0)
    return counts


def groetzsch_rows():
    H=[0]*11
    def edge(i,j):
        H[i]|=1<<j
        H[j]|=1<<i
    for i in range(5):
        edge(i,(i+1)%5)
        edge(i+5,(i-1)%5)
        edge(i+5,(i+1)%5)
        edge(i+5,10)
    return H


def main(original):
    A=read(original,ORIGINAL_SHA)['source_rows']
    levels=json.loads((BASE/'original-circular-four-levels.json').read_bytes())
    upper=json.loads((BASE/'original-three-colour-complement.json').read_bytes())
    source4=json.loads((BASE/'original-circular-domains-replay.json').read_bytes())
    prior=set()
    results={}; region={}
    for d in (1,2,3):
        record=levels[str(d)]
        pos={int(m):v for m,v in record['maximal_witnesses'].items()}
        neg=record['minimal_exclusions']
        home=downset(pos)
        assert len(home)==record['total_domains']
        assert prior<=home and upset(neg)==ALL-home
        # Every listed non-edge-preserving domain is obstructed at the claimed target.
        assert all(find_hom(A,m,d) is None for m in neg)
        edges=0;fibre=Counter()
        for m,phi in pos.items():
            assert len(phi)==16 and indices(m)==[i for i,c in enumerate(phi)if c>=0]
            edges+=check_edge_images(A,phi,d)
            if d==2:
                fibre[max(phi.count(i)for i in range(5))]+=1
            if d==3:
                worst=0
                for i in range(8):
                    small=fold(phi,3,i)
                    edges+=check_edge_images(A,small,2)
                    worst=max(worst,max(small.count(c)for c in range(5)))
                fibre[worst]+=1
        assert all(all((m|(1<<j))not in home for j in indices(65535^m))for m in pos)
        assert all(all((m^(1<<j)) in home for j in indices(m))for m in neg)
        by_type={}
        for m in neg:
            for representative in by_type:
                if representative.bit_count()==m.bit_count() and induces_isomorphism(A,m,A,representative) is not None:
                    by_type[representative]+=1
                    break
            else:
                by_type[m]=1
        region[d]=home
        results[d]={'positive':len(home),'new':len(home-prior),'maximal_domains':len(pos),
                    'minimal_exclusions':len(neg),'minimal_exclusions_by_size':dict(Counter(m.bit_count()for m in neg)),
                    'induced_exclusions_by_isomorphism_representative':by_type,
                    'physical_edge_images_verified':edges,'final_five_cycle_fibre_size_counts':dict(fibre)}
        prior=home
    assert set(results[2]['minimal_exclusions_by_size'])=={8}
    assert set(results[3]['minimal_exclusions_by_size'])=={9,11}
    acyclic=downset(source4['maximal_domains'])
    assert region[3]<=acyclic and len(acyclic)==63068
    # The first two Farey gaps have no intermediate ratio realized on the size-8/11 obstructions.
    for n,lo,hi in ((8,Q(5,2),Q(8,3)),(11,Q(8,3),Q(11,4))):
        assert {Q(p,q)for p in range(1,n+1)for q in range(1,n+1)if lo<Q(p,q)<=hi}=={hi}
    ordinary=acyclic.copy()
    for m,phi in upper['new_maximal_maps'].items():
        m=int(m);assert indices(m)==[i for i,c in enumerate(phi)if 0<=c<3]
        assert all(phi[u]!=phi[v] for u in indices(m) for v in indices(A[u]&m))
        ordinary.update(downset([m]))
    critical=upper['minimal_exclusions'];assert len(critical)==22 and upset(critical)==ALL-ordinary
    M=groetzsch_rows();cert={}
    assert proper_orientations(2047,M,3)==[0,0]
    assert proper_orientations(2047,M,4)==[3120,0]
    for m in critical:
        logical=induces_isomorphism(A,m,M,2047)
        assert logical is not None
        cert[m]=logical
        assert all((m^(1<<v))in ordinary for v in indices(m))
    # A single original physical four-colouring supplies the upper bound on every support.
    order=[-1]*16
    def four_left(k):
        if k==16:return True
        for c in range(4):
            if all(order[u]!=c for u in indices(A[k]) if u<k):
                order[k]=c
                if four_left(k+1):return True
        order[k]=-1
        return False
    assert four_left(0)
    assert all(order[u]!=order[v]for u in range(16)for v in indices(A[u]))
    edgeless={m for m in ALL if all(not A[i]&m for i in indices(m))}
    assert edgeless<=region[1]
    counts={'empty':1,'1':len(edgeless)-1,'2':len(region[1]-edgeless),'5/2':len(region[2]-region[1]),
            '8/3':len(region[3]-region[2]),'11/4':len(acyclic-region[3]),'3':len(ordinary-acyclic),'4':len(ALL-ordinary)}
    assert sum(counts.values())==65536
    assert [counts[x]for x in ['empty','1','2','5/2','8/3','11/4','3','4']]==[1,442,27594,27828,7047,156,2255,213]
    return {'original_sha256':ORIGINAL_SHA,'counts_by_circular_chromatic_number':counts,'Andrasfai_levels':results,
            'ordinary_three_colourable':len(ordinary),'ordinary_four_chromatic':len(ALL-ordinary),
            'whole_graph_colour_witness':order,'primitive_four_chromatic_model':'Mycielski of C5',
            'model_adjacency_rows':M,'four_colourings_first_colour_zero':3120,'acyclic_cyclic_four_orientations':0,
            'labelled_maps_of_all_22_four_chromatic_obstructions':cert,
            'sha256_inputs':{n:sha256((BASE/n).read_bytes()).hexdigest() for n in [
                'original-circular-domains-replay.json','original-circular-four-levels.json','original-three-colour-complement.json']}}

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--original',type=Path,default=BASE.parent/'vega16-support-certificates.json')
    args=p.parse_args()
    print(json.dumps(main(args.original),indent=2))
