"""Independent integer inequalities for all deficient partitions not already excluded."""
import json
from math import comb
from fractions import Fraction
from functools import cache
from itertools import combinations, product
from sympy import Matrix, zeros, eye
from sympy.matrices.normalforms import hermite_normal_form

def projected(m):
    n=comb(m,3); k=comb(m-1,2); cap=comb(m-1,3)
    minimum=[None]*(cap+1)
    pair_count=0
    for r in range(3,cap):
        maxh=min(cap,2**r-1,2**(r-1)+5,7*r//2)
        for h in range(r+1,maxh+1):
            pair_count+=1
            if minimum[h] is None:minimum[h]=r
    worst=None
    for h,r in enumerate(minimum):
        if r is None:continue
        # Any other admissible binary rank for h has greater or equal lower bound.
        required_square=(2**(h-r)*3**(r+1))**2
        top1,bot1=(6*(m-3))**h,m**h
        top2,bot2=6**h*(n-h)**k,n**k
        if top1*bot2 <= top2*bot1: num,den=top1,bot1*required_square
        else:num,den=top2,bot2*required_square
        assert num<den
        if worst is None or num*worst[1]>worst[0]*den:worst=(num,den,h,r)
    if worst is None:return {'m':m,'possible_hr_pairs':0}
    num,den,h,r=worst;f=Fraction(num,den)
    return {'m':m,'possible_hr_pairs':pair_count,'h':h,'r2':r,'exact':[str(f.numerator),str(f.denominator)],'approx':float(f)}

def facets(t):return [t[:i]+t[i+1:] for i in range(len(t))]
def boundary(rows,cols):
    idx={t:i for i,t in enumerate(rows)}; mat=zeros(len(rows),len(cols))
    for i,t in enumerate(cols):
        for j,f in enumerate(facets(t)):
            if f in idx:mat[idx[f],i]=(-1)**j
    return mat
def check_two_tree():
    # Incomplete original graph K is two 4-simplices attached at a triangle.
    p=[(0,1,2,3,4),(0,1,2,5,6)]; sets={k:sorted({t for s in p for t in combinations(s,k)}) for k in range(1,5)}
    edges=sets[2]; tri=sets[3]; tetra=sets[4]
    chords=[e for e in edges if 0 not in e]; coordinates=boundary(chords,tri)
    cone=[tri.index((0,*e)) for e in chords];other=[i for i in range(len(tri)) if i not in cone]
    columns=[tri[i] for i in cone+other]
    D=boundary(chords,columns); E=boundary(columns,tetra)
    assert D[:,:len(cone)]==eye(len(cone)); assert (D*E).is_zero_matrix
    kernel=(-D[:,len(cone):]).col_join(eye(len(other)))
    assert hermite_normal_form(kernel)==hermite_normal_form(E)
    for red in [[j for j in range(len(columns)) if (j*5+c)%9 in [0,2,4,7]] for c in range(4)]:
        C=D[:,red]*E[red,:]
        assert hermite_normal_form(C)==hermite_normal_form(D[:,red]*kernel[red,:])
        assert max(sum(int(v)**2 for v in C[:,j]) for j in range(C.cols))<=4
    f=next(iter(tetra));B=boundary(edges,facets(f));signs=[1,-1,1,-1]
    counts=set()
    for coloring in product((0,1),repeat=4):
        z=B*Matrix([u*s for u,s in zip(coloring,signs)])
        assert all(abs(int(i))<=1 for i in z)
        counts.add(sum(int(i)**2 for i in z))
    return {'graph_vertices':7,'edges':len(edges),'complete_graph_edges':21,'triangles':len(tri),'tetrahedra':len(tetra),
            'graph_chord_rows':len(chords),'integral_relation_rank':len(other),'exact_integer_relations_and_4_interface_HNFs_match':True,
            'squared_norms_of_all_16_K4_cut_colorings':sorted(counts)}
assert 5**4*2**3>3**7
print(json.dumps({'bounds':[projected(m) for m in range(4,21)],
 'all_m_odd_q_test':'(5/2)^4 > (3/2)^7 by integer multiplication; r>=2h/7 then compares full-column norm to forced 2,q divisibility.',
 'incomplete_graph_two_tree_test':check_two_tree()},indent=2))
