"""A genuine 144-vertex blowup in the exceptional three-block case."""
import json
from itertools import combinations


def circular(k):
    n = 6*k
    return [{j for j in range(n) if min((j-i)%n,(i-j)%n) in range(k,2*k)} for i in range(n)]


def test_hom(source, target):
    m = len(target)
    bits = [sum(1<<v for v in row) for row in target]
    union = [0]*(1<<m)
    for j in range(1,len(union)):
        bit=j & -j
        union[j]=union[j^bit] | bits[bit.bit_length()-1]
    nodes=0
    def go(d,queue):
        nonlocal nodes
        nodes += 1
        while queue:
            u=queue.pop()
            for v in sorted(source[u]):
                reduced=d[v] & union[d[u]]
                if not reduced:
                    return False
                if reduced!=d[v]:
                    d[v]=reduced
                    queue.append(v)
        left=[k for k,v in enumerate(d) if v.bit_count()>1]
        if not left:
            return True
        v=min(left,key=lambda k:(d[k].bit_count(),sum(d[j].bit_count() for j in source[k]),k))
        mask=d[v]
        while mask:
            bit=mask & -mask
            nd=d[:]
            nd[v]=bit
            if go(nd,[v]):
                return True
            mask ^= bit
        return False
    result=go([(1<<m)-1]*len(source),list(range(len(source))))
    return {'homomorphism_exists':result,'search_states':nodes}


def construct(k=3):
    # New shell 0..5 = (old A0,B1,X1,A1,B0,X0).
    # Central phases 0,1,2 = old A2,B2,X2; their attachment sites follow.
    core=circular(k)
    n=8+6*k
    graph=[set() for _ in range(n)]
    def join(i,j):
        graph[i].add(j)
        graph[j].add(i)
    for i in range(6):
        join(i,(i+1)%6)
    phase=[None]*6+[0,1]+[(i//k)%3 for i in range(6*k)]
    still=[(1,4),(0,3),(2,5)]
    for i in range(6,n):
        for j in still[phase[i]]:
            join(i,j)
    for i,row in enumerate(core):
        for j in row:
            join(8+i,8+j)
        if phase[8+i]==2:
            join(6,8+i)
            join(7,8+i)
    return graph,phase


def main():
    g,ph=construct()
    units=[9,9,3,9,9,3,6,6]+[5]*18
    assert sum(units)==144 and all(sum(units[j] for j in ring)==48 for ring in g)
    empty=[]
    for i,j in combinations(range(len(g)),2):
        cm=g[i] & g[j]
        if j in g[i]:
            assert not cm
        elif not cm:
            empty.append((i,j))
    assert not empty
    old_landmarks=[0,3,6,4,1,7] # old A0,A1,A2,B0,B1,B2
    old_land_edges=[(i,j) for i,j in combinations(range(6),2)
                    if old_landmarks[j] in g[old_landmarks[i]]]
    assert all(len(set(old_landmarks)&ring)==2 for ring in g)
    assert len(old_land_edges)==6
    assert [sum(units[i] for i in range(8,len(g)) if ph[i]==c) for c in range(3)]==[30,30,30]
    assert all(j in g[i] for i in range(8,26) if ph[i]==0 for j in [i+3])
    # The six disjoint 5-by-5 complete bipartite blocks certify a matching of mass 30/144.
    centerA=[i for i in range(8,26) if ph[i]==0]
    assert len({i+3 for i in centerA})==6 and all(ph[i+3]==1 for i in centerA)
    vega_rows=[[2,3,5,8],[3,4,5,8],[0,4,6,9],[0,1,6,9],[1,2,7,10],
               [0,1,6,10,11],[2,3,5,7,12],[4,6,8,11],[0,1,7,9,12],
               [2,3,8,10,11],[4,5,9,12],[5,7,9,12],[6,8,10,11]]
    homs={name:test_hom(circular(3),target) for name,target in
          [('two_column_H2',circular(2)),('original_Vega13',list(map(set,vega_rows)))]}
    assert all(not r['homomorphism_exists'] for r in homs.values())
    # An explicit half for this point independently of either homomorphism.
    target=72
    best=(10**8,None)
    from random import Random
    rng=Random(113)
    for _ in range(12000):
        order=list(range(len(g)))
        rng.shuffle(order)
        sel=[0]*len(g)
        left=target
        for i in order:
            use=min(left,units[i]);sel[i]=use;left-=use
        e=sum(sel[i]*sel[j] for i in range(len(g)) for j in g[i] if i<j)
        if e<best[0]:
            best=e,sel
    assert sum(best[1])==target and 50*best[0]<144**2
    print(json.dumps({'type_weights_in_units_of_1_over_144':units,
        'all_degree':48,'triangle_free':True,'maximal':True,'old_landmark_indices':old_landmarks,
        'old_landmark_edges':old_land_edges,'new_full_shell_mass':'7/24',
        'original_diagonal_matching_lower_bound':'5/24','least_original_X_mass':'1/48',
        'homomorphisms_from_induced_H3':homs,'class_members_of_strict_half':best[1],
        'integer_ordinary_half_edges':best[0], 'integer_ordinary_half_size':72},indent=2,sort_keys=True))


if __name__=='__main__':
    main()
