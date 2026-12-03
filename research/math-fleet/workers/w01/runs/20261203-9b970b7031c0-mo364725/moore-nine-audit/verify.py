"""Audit signed lattice and triangulated sphere domains; no construction of a 3-complex."""
from collections import Counter, defaultdict
from fractions import Fraction
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
DEG = {'a0': 2, 'a1': 2, 'a2': 2, 'a3': 2, 'b0': 3, 'b1': 3, 'b2': 3, 'c': 4, 'd': 6}
REL = {
    'A1': (['a1'], 'a0'), 'A2': (['a2'], 'a0'), 'A3': (['a3'], 'a0'),
    'B1': (['b1'], 'b0'), 'B2': (['b2'], 'b0'),
    'C': (['a1', 'a2'], 'c'), 'D': (['a3', 'c'], 'd'), 'E': (['b1', 'b2'], 'd')
}
BALL_SIGNS = [-1, -1, -1, 1, 1, 1, 1, -1]

def det(matrix):
    a = [list(map(Fraction,row)) for row in matrix]
    sign = 1
    for j in range(len(a)):
        p = next((i for i in range(j,len(a)) if a[i][j]),None)
        if p is None:
            return 0
        if p != j:
            sign *= -1
            a[p],a[j] = a[j],a[p]
        for i in range(j+1,len(a)):
            ratio=a[i][j]/a[j][j]
            a[i]=[x-ratio*y for x,y in zip(a[i],a[j])]
    result=Fraction(sign)
    for j in range(len(a)):
        result*=a[j][j]
    assert result.denominator==1
    return result.numerator

def connected(adjacency):
    seen=set()
    stack=[next(iter(adjacency))]
    while stack:
        v=stack.pop()
        if v not in seen:
            seen.add(v)
            stack.extend(set(adjacency[v])-seen)
    return len(seen)==len(adjacency)

def parity(simplex):
    return (-1)**sum(x>y for x,y in combinations(simplex,2))

def sphere(name, positive, negative):
    d=DEG[negative]
    assert sum(DEG[s] for s in positive)==d
    zero=('junction',0,0)
    circles=[]
    target_vertex={zero:('base',0,0)}
    for loop,s in enumerate(positive):
        path=[zero]+[('loop',loop,i) for i in range(1,3*DEG[s])]
        target_vertex.update({v:('base',0,i%3) for i,v in enumerate(path)})
        circles.append(path)
    domain=[]
    pushed=Counter()
    expected=Counter()
    # A disk's boundary orientation is the listed circle direction.
    # In the outer disk the positive parametrization follows the concatenation,
    # and reversing its fundamental class gives the opposite orientation.
    disks=[(s,path,1) for s,path in zip(positive,circles)]
    disks.append((negative,sum(circles,[]),-1))
    for si,(sheet,path,sign) in enumerate(disks):
        L=len(path)
        ring=[('ring',si,i) for i in range(L)]
        cap=('cap',si,0)
        target_ring=[('ring',sheet,i) for i in range(L)]
        target_cap=('cap',sheet,0)
        target_vertex.update(dict(zip(ring,target_ring)))
        target_vertex[cap]=target_cap
        for i in range(L):
            j=(i+1)%L
            ti=('base',0,i%3)
            tj=('base',0,j%3)
            for tri,expected_tri in zip(
                    [(path[i],path[j],ring[j]),(path[i],ring[j],ring[i]),(ring[i],ring[j],cap)],
                    [(ti,tj,target_ring[j]),(ti,target_ring[j],target_ring[i]),(target_ring[i],target_ring[j],target_cap)]):
                assert len(set(tri))==3
                mapped=tuple(target_vertex[v] for v in tri)
                assert mapped==expected_tri and len(set(mapped))==3
                domain.append((tri,sign))
                pushed[tuple(sorted(mapped))]+=sign*parity(mapped)
                expected[tuple(sorted(expected_tri))]+=sign*parity(expected_tri)
    assert pushed==expected and all(abs(a)==1 for a in pushed.values())
    assert len(domain)==len({tuple(sorted(f)) for f,_ in domain})==len(expected)
    boundary=Counter()
    links=defaultdict(lambda:defaultdict(set))
    edge_incidence=defaultdict(set)
    for i,(f,sign) in enumerate(domain):
        for k in range(3):
            x,y,z=f[k],f[(k+1)%3],f[(k+2)%3]
            links[x][y].add(z)
            links[x][z].add(y)
            edge=tuple(sorted((y,z)))
            boundary[edge]+=sign*(1 if y<z else -1)
            edge_incidence[edge].add(i)
    assert not any(boundary.values()) and all(len(v)==2 for v in edge_incidence.values())
    assert all(connected(link) and all(len(nbs)==2 for nbs in link.values()) for link in links.values())
    dual=defaultdict(set)
    for i,j in edge_incidence.values():
        dual[i].add(j)
        dual[j].add(i)
    assert connected(dual)
    euler=len(links)-len(edge_incidence)+len(domain)
    assert euler==2
    return {'basis_name':name,'positive_sheets':positive,'negative_sheet':negative,
            'genus':0,'euler_characteristic':euler,'f_vector':[len(links),len(edge_incidence),len(domain)],
            'junction_link_length':len(links[zero]),'vertex_links_checked':len(links),
            'every_link_connected_2_regular':True,'every_edge_has_two_incident_triangles':True,
            'signed_fundamental_chain_boundary_zero':True,'mapped_triangles_nondegenerate_and_distinct':len(expected),
            'signed_triangle_pushforward':{s:1 for s in positive}|{negative:-1}}

def main():
    vectors=[[int(s in a)-int(s==b) for a,b in REL.values()] for s in DEG]
    assert all(sum(d*v for d,v in zip(DEG.values(),col))==0 for col in zip(*vectors))
    minors=[det(vectors[:j]+vectors[j+1:]) for j in range(len(DEG))]
    assert list(map(abs,minors))==list(DEG.values())
    signed=[sum(x*y for x,y in zip(row,BALL_SIGNS)) for row in vectors]
    assert signed==[3,0,0,0,-2,0,0,0,0]
    ordinary={}
    seams={}
    for s,row in zip(DEG,vectors):
        labelled={label:value*orient for label,value,orient in zip(REL,row,BALL_SIGNS) if value}
        if sum(labelled.values())==0:
            assert sorted(labelled.values())==[-1,1]
            ordinary[s]=list(labelled)
        else:
            seams[s]=labelled
    adj=defaultdict(set)
    for x,y in ordinary.values():
        adj[x].add(y);adj[y].add(x)
    assert len(ordinary)==7 and len(adj)==8 and connected(adj)
    out={'scope':'Independent exact arithmetic, signed surface triangulations, local incidence hypotheses for ordinary coherent fillings. No 3-complex or global simplicial counterexample generated.',
        'degrees':DEG,'act_on_column_basis':list(REL),'sheet_relation_matrix':vectors,
        'maximal_minors_delete_one_row':dict(zip(DEG,minors)),'kernel_saturated_index':1,
        'H2_rank_before_fill':8,'H1_group_orders_for_spanning_rational_two_trees':list(sorted(set(map(abs,minors)))),
        'sphere_maps':[sphere(k,a,b) for k,(a,b) in REL.items()],
        'normalized_ball_orientations':dict(zip(REL,BALL_SIGNS)),
        'regular_sheet_adjacency_tree':ordinary,'remaining_signed_branch_rows':seams}
    raw=(json.dumps(out,indent=2)+'\n').encode()
    (HERE/'certificate.json').write_bytes(raw)
    print('All exact checks passed.',len(out['sphere_maps']),'spheres;', sum(s['mapped_triangles_nondegenerate_and_distinct'] for s in out['sphere_maps']), 'mapped triangles. SHA256',sha256(raw).hexdigest())
if __name__=='__main__':
    main()
