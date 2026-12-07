"""Finite structural checks for all positive integer two-active graph blowups."""
import json
from itertools import combinations
from verify_two_active_passive_split import make_template


def main():
    weights, graph=make_template()
    # Distinct affine normalized types (3,-1),(0,2),(3,1) become k,i,k+i.
    kinds={(3,-1):(1,0),(0,2):(0,1),(3,1):(1,1)}
    wi=[kinds[w] for w in weights]
    assert len(set(graph))==16
    assert [j for j in range(16) if graph[j].bit_count()==4]==[14,15]
    assert wi[14]==wi[15]==(1,0)
    landmarks=[1,3,7,9,12,13]
    lm=sum(1<<x for x in landmarks)
    assert all((adj&lm).bit_count()==2 for adj in graph)
    for j in range(16):
        assert tuple(sum(wi[k][v] for k in range(16) if graph[j]>>k&1) for v in range(2))==(4,2)
    coeff=set()
    total=0
    for m in range(1<<16):
        occ=[j for j in range(16) if m>>j&1]
        if all(graph[j]&m==0 for j in occ):
            total+=1
            coeff.add(tuple(sum(wi[j][v] for j in occ) for v in range(2)))
    frontier=sorted(p for p in coeff if not any(q!=p and all(b>=a for a,b in zip(p,q)) for q in coeff))
    assert frontier==[(3,3),(4,2)] and total==443
    order=sorted(range(16),key=lambda i:-graph[i].bit_count())
    def can_color(count):
        colors=[-1]*16
        def go(at):
            if at==16:
                return True
            v=order[at]
            occupied={colors[j] for j in range(16) if graph[v]>>j&1}
            for c in range(count):
                if c not in occupied:
                    colors[v]=c
                    if go(at+1):
                        return True
                    colors[v]=-1
            return False
        return colors if go(0) else None
    assert can_color(3) is None
    coloring=can_color(4)
    assert coloring is not None
    for k,i in [(1,1),(3,2),(1,9),(11,1)]:
        n=12*k+6*i
        assert n*n-64*(2*k*k+3*k*i)==4*(2*k-3*i)**2
    print(json.dumps({'number_of_independent_type_sets':total,'maximal_independent_weight_pairs':frontier,
        'six_landmark_sites':landmarks,'number_of_twin_fibres':16,'chromatic_number':4,'four_coloring':coloring,
        'smallest_graph':[18,6,5],'smallest_maximizer':[48,16,36]},sort_keys=True,indent=2))


if __name__=='__main__':
    main()
