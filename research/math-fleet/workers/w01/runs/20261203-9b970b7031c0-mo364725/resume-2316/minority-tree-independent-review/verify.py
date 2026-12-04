"""Independent chain-level arithmetic for minority-tree elimination and recoloring."""
from collections import Counter,deque
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import json
from sympy import GF, Matrix, ZZ
from sympy.polys.matrices import DomainMatrix
from sympy.matrices.normalforms import smith_normal_form


HERE=Path(__file__).resolve().parent
ROOT=HERE.parent
NOTES=ROOT/'signed-basis'/'n4-interface'/'tree-elimination'
EARLIER=ROOT/'nine-minor-independent-review'


def subfaces(top,size):
    return sorted(set(frozenset(s) for f in top for s in combinations(sorted(f),size)),key=tuple_key)


def tuple_key(v):
    return tuple(sorted(v))


def boundary(rows,cols):
    def entry(r,c):
        if not r<c or len(c)!=len(r)+1: return 0
        return (-1)**sum(x<next(iter(c-r)) for x in c)
    return Matrix([[entry(r,c) for c in cols] for r in rows])


def chains(absolute_facets):
    ts=subfaces(absolute_facets,4)
    us=subfaces(absolute_facets,5)
    rs=subfaces(absolute_facets,3)
    d,q=boundary(rs,ts),boundary(ts,us)
    assert d*q==Matrix.zeros(len(rs),len(us))
    return rs,ts,us,d,q


def smith(A):
    return [abs(int(x)) for x in smith_normal_form(A,domain=ZZ).diagonal() if x]


def rank(A,p):
    if not p: return int(A.rank())
    return rowrank(A.tolist(),p)


def rowrank(rows,p):
    span={}
    for w in rows:
        v=[int(x)%p for x in w]
        for i in range(len(v)):
            if not v[i]:continue
            if i in span:
                pivot=span[i]
                k=v[i]
                v=[(a-k*b)%p for a,b in zip(v,pivot)]
            else:
                k=pow(v[i],-1,p)
                span[i]=[k*a%p for a in v]
                break
    return len(span)


def matrix_ranks(A):
    return {str(p):rank(A,p) for p in [0,2,3]}


def cone_example():
    independent=json.loads((EARLIER/'recount.json').read_text())
    perm=json.loads((EARLIER/'receipt.json').read_text())['independent_order8_to_author_vertex_image_zero_based']
    def cone(mask):
        return frozenset([7]+[perm[i] for i in range(len(perm)) if mask>>i&1])
    blue=[cone(m) for m in independent['unique_order8_rows']]
    upper=[cone(m) for m in independent['unique_order8_columns']]
    old=json.loads((NOTES/'exception-receipt.json').read_text())
    assert set(blue)==set(map(frozenset,old['blue_tetrahedra'])) and set(upper)==set(map(frozenset,old['upper_simplices']))
    trs,tets,us,d,q=chains(upper)
    B=[tets.index(t) for t in blue];R=[i for i in range(len(tets)) if i not in B]
    qb=q[B,:]
    assert smith(qb)==[1]*7+[3]
    edgecols=[i for i in range(len(us)) if sum(abs(x) for x in qb[:,i])==2]
    last,=set(range(len(us)))-set(edgecols)
    edges=qb[:,edgecols]
    all_cof=[(-1)**i*int(edges[[j for j in range(8) if i!=j],:].det()) for i in range(8)]
    assert set(map(abs,all_cof))=={1} and Matrix([all_cof])*edges==Matrix.zeros(1,7)
    assert abs(sum(c*x for c,x in zip(all_cof,qb[:,last])))==3
    # The integer class of e_i has order equal to the lcm of the denominators
    # of its coordinates in the full-rank square qb.
    inv=qb.inv()
    assert all(any(z.q==3 for z in inv[:,j]) and all(z.q in (1,3) for z in inv[:,j]) for j in range(8))
    assert all(rank(qb,3)==rank(qb[[j for j in range(8) if j!=k],:],3)==7 for k in range(8))
    c=d[:,B]*qb
    assert c==-d[:,R]*q[R,:]
    assert smith(d)==[1]*23 and smith(q)==[1]*8 and int(d.rank())+int(q.rank())==len(tets)
    assert matrix_ranks(c)==old['interface_ranks']
    assert {n:matrix_ranks(v) for n,v in [('red',d[:,R]),('blue',d[:,B]),('all',d)]}==old['tetrahedron_boundary_ranks']
    pos=[{i for i,e in enumerate(qb[:,j]) if e} for j in edgecols]
    graph={j:set() for j in range(8)}
    for a,b in pos:
        graph[a].add(b);graph[b].add(a)
    center,=[i for i in graph if len(graph[i])==3]
    dist={center:0};queue=deque([center])
    while queue:
        i=queue.popleft()
        for j in graph[i]:
            if j not in dist: dist[j]=dist[i]+1;queue.append(j)
    leaves={i for i in graph if len(graph[i])==1}
    assert len(dist)==8 and leaves=={i for i,x in enumerate(qb[:,last]) if x}
    arms=sorted(dist[i] for i in leaves)
    assert arms==[1,3,3] and frozenset.intersection(*blue)=={7}
    ternary_relation=DomainMatrix.from_Matrix(d[:,R]).convert_to(GF(3)).nullspace().to_Matrix()
    assert ternary_relation.rows==1
    support=[R[i] for i,x in enumerate(ternary_relation.tolist()[0]) if x]
    assert len(support)==23 and rank(q[support,:],2)==8
    return dict(disjoint_cycle_test=dict(ternary_support_size=len(support),opposite_binary_rank=rank(q[support,:],2)),
                face_numbers=[len(subfaces(upper,k)) for k in range(1,6)],blue_projection_smith=smith(qb),
                kernel_tree_cofactors=all_cof,majority_multiplier=int((Matrix([all_cof])*qb[:,last])[0]),
                arm_lengths=arms,orders_each_blue_node=[3]*8,interface_smith=smith(c),
                interface_ranks=matrix_ranks(c),ranks_by_color=old['tetrahedron_boundary_ranks'])


def recolor_example():
    top=[frozenset(range(5)),frozenset([0,1,2,3,5])]
    S=[frozenset([0,1,2,3]),frozenset([0,1,2,4])]
    single=[frozenset([0,1,3,5]),frozenset([0,2,3,5])]
    flaps=[f|{6+i} for i,f in enumerate(subfaces(S,3))]
    tr,ts,us,d,q=chains(top+flaps)
    ri=[ts.index(t) for t in S+single+flaps];si=ri[:2]
    bi=[i for i in range(len(ts)) if i not in ri]
    rb=[i for i in ri if i not in si]
    before=[rank(d[:,ri],2),rank(d[:,bi],3)]
    after=[rank(d[:,rb],2),rank(d[:,bi+si],3)]
    er=[sum(int(q[k,i]) for k in si)%2 for i in range(len(us))]
    equalblue=[i for i in bi if [int(x)%2 for x in q[i,:]]==er]
    assert len(equalblue)>0
    old=json.loads((NOTES/'recoloring-receipt.json').read_text())
    assert before==old['before_binary_red_ternary_blue_ranks'] and after==old['after_binary_red_ternary_blue_ranks']
    assert er==old['binary_tree_incidence_parities']
    assert all(any(f.issubset(ts[i]) for i in rb) for f in subfaces(S,3))
    assert all(rank(q[ri,:],p)==rank(q[[i for i in ri if i!=j],:],p) for p in (0,2,3) for j in si)
    restriction=rank(q[bi+si,:],2)-rank(q[bi,:],2)
    assert restriction==0 and before[0]-after[0]==len(si)-restriction
    return dict(face_numbers=[len(subfaces(top+flaps,k)) for k in range(1,6)],before=before,after=after,
                binary_restriction=restriction,blue_gain=after[1]-before[1],all_parity_witnesses=[sorted(ts[i]) for i in equalblue],
                no_red_node_is_a_coloop=[0,2,3])


def all_core_transfers():
    # Check every cut and every simultaneous red -> blue transfer in the
    # two-4-simplex core, without using author code or assuming an extremal cut.
    upper=[frozenset(range(5)),frozenset([0,1,2,3,5])]
    _,ts,_,d,q=chains(upper)
    n=len(ts);allbits=(1<<n)-1
    field={};qr={}
    fullq=int(q.rank())
    for p in (2,3):
        dx=d.T.tolist();qx=q.tolist()
        for m in range(1<<n):
            ix=[i for i in range(n) if m>>i&1]
            field[p,m]=rowrank([dx[i] for i in ix],p)
            qr[p,m]=rowrank([qx[i] for i in ix],p)
            assert field[p,m]==len(ix)-fullq+rowrank([qx[i] for i in range(n) if i not in ix],p)
    ncase=0;delta=Counter();elem=Counter()
    for R in range(1<<n):
        B=allbits^R
        sigma=[(R&sum(1<<i for i,v in enumerate(ts) if v<=u)) for u in upper]
        S=R
        while S:
            redloss=field[2,R]-field[2,R^S]
            gain=field[3,B|S]-field[3,B]
            proj=qr[2,B|S]-qr[2,B]
            assert redloss==S.bit_count()-proj
            assert gain==S.bit_count()-(qr[3,R]-qr[3,R^S])
            delta[gain-redloss]+=1;ncase+=1
            # A single red minority 2-node component gives a direct check of
            # the rank-one upper bound after a transfer of both of its vertices.
            if S.bit_count()==2 and S in sigma:
                assert gain in (0,1)
                elem[gain,redloss]+=1
            S=(S-1)&R
    assert ncase==3**n-2**n
    return dict(tetrahedra=n,colored_transfer_pairs=ncase,objective_changes=dict(sorted(delta.items())),
                red_minority_pair_gain_loss={str(k):v for k,v in sorted(elem.items())})


def main():
    inputs=[NOTES/'LOCAL-MAJORITY-ELIMINATION.md',NOTES/'check_exception.py',NOTES/'exception-receipt.json',
            NOTES/'EXTREMAL-SETWISE-RECOLORING.md',NOTES/'DISJOINT-CYCLE-CUTS.md',
            NOTES/'check_recoloring.py',NOTES/'recoloring-receipt.json',EARLIER/'SHA256SUMS',
            ROOT/'interface-rank-independent-review'/'SHA256SUMS']
    return dict(inputs={str(p.relative_to(ROOT)):sha256(p.read_bytes()).hexdigest() for p in inputs},
                cone=cone_example(),recoloring=recolor_example(),all_two_simplex_transfers=all_core_transfers())


if __name__=='__main__':
    print(json.dumps(main(),indent=2,sort_keys=True))
