"""Check the nonasymptotic inequalities and the local interface models independently."""
from itertools import combinations, product
from fractions import Fraction
from math import comb
from sympy import Matrix, eye, zeros
from sympy.matrices.normalforms import hermite_normal_form
import json

def facets(t):
    return [t[:k]+t[k+1:] for k in range(len(t))]

def boundary(rows,cols):
    idx={t:i for i,t in enumerate(rows)}
    d=zeros(len(rows),len(cols))
    for j,t in enumerate(cols):
        for i,r in enumerate(facets(t)):
            if r in idx:d[idx[r],j]=(-1)**i
    return d


def arithmetic(m):
    N=comb(m,3); K=comb(m-1,2); R=comb(m-1,3)
    worst=None; checked=0
    for h in range(1,R+1):
        # Start on the unnormalised squared determinant bounds, with denominators explicit.
        diagonal=Fraction((6*(m-3))**h,m**h)
        compressed=Fraction((6**h)*(N-h)**K,N**K)
        upper=min(diagonal,compressed)
        for r2 in range(3,h):
            if h>2**r2-1 or h>2**(r2-1)+5:continue
            # Largest still deficient odd rank and smallest odd prime minimize the integer lower bound.
            rq=h-r2-1
            lower=(2**(h-r2)*3**(h-rq))**2
            assert upper.numerator < lower*upper.denominator
            ratio=upper/lower
            if worst is None or ratio>worst[0]:worst=(ratio,h,r2)
            checked+=1
    if worst is None:return {'m':m,'feasible_h_r2_pairs':0}
    q,h,r=worst
    return {'m':m,'feasible_h_r2_pairs':checked,'worst_h':h,'worst_r2':r,'exact_upper_over_lower':[str(q.numerator),str(q.denominator)],'approx':float(q)}

def local_geometry():
    v=tuple(range(6)); triangles=list(combinations(v,3))
    f=(0,1,2,3,4); g=(0,1,2,3,5)
    tets=sorted(set(facets(f))|set(facets(g)))
    ds=boundary(triangles,tets)
    D4=boundary(tets,[f,g])
    neighbors=[]
    checked=0;maxminor=0;norms=set()
    for col in range(2):
        neighbors.append([int(a) for a in D4[:,col]])
    for colors in product(range(2),repeat=len(tets)):
        interfaces=[]
        for code in neighbors:
            c=[sum(int(ds[i,j])*code[j]*colors[j] for j in range(len(tets))) for i in range(len(triangles))]
            assert all(a in [-1,0,1] for a in c)
            assert sum(a*a for a in c)<=6
            norms.add(sum(a*a for a in c));interfaces.append(c)
        x,y=interfaces
        for i,j in combinations(range(len(triangles)),2):
            delta=x[i]*y[j]-x[j]*y[i]
            assert abs(delta)<=1
            maxminor=max(maxminor,abs(delta));checked+=1
    return {'consistent_colorings_of_two_incident_4_simplices':2**len(tets),'all_two_row_minor_checks':checked,
            'max_abs_minor':maxminor,'possible_squared_norms':sorted(norms)}

def relative_test():
    vertices=tuple(range(6));tri=list(combinations(vertices,3));tets=list(combinations(vertices,4))
    four=list(combinations(vertices,5));face2=boundary(list(combinations(vertices,2)),tri)
    # A cone 2-tree plus two elementary triangle / tetrahedron pairs.
    old=[(0,1,2,3),(0,1,3,4)]; added={t[1:] for t in old}
    M=[t for t in tri if 0 not in t and t not in added]
    order=[(0,*t) for t in M]+[t for t in tets if t not in old and 0 not in t]
    D=boundary(M,order); E=boundary(order,four)
    n=len(M);assert D[:,:n]==eye(n) and (D*E).is_zero_matrix
    kernel=(-D[:,n:]).col_join(eye(len(order)-n))
    assert hermite_normal_form(kernel)==hermite_normal_form(E)
    splitresults=[]
    for red in [[j for j in range(len(order)) if (j*7+c)%11 in (0,2,3,4,7,10)] for c in range(7)]:
        I1=D[:,red]*kernel[red,:]; I2=D[:,red]*E[red,:]
        assert hermite_normal_form(I1)==hermite_normal_form(I2)
        splitresults.append(int(I1.rank()))
    P=eye(len(tri))-(face2.T*face2)/len(vertices)
    assert P*P==P and P.T==P and all(x==Fraction(1,2) for x in P.diagonal()) and face2*P==zeros(face2.rows,len(tri))
    return {'example':'complete-graph cone 2-tree on six vertices plus two old tetrahedra added by elementary expansion','relative_rows':n,'nonmandatory_columns':len(order),
            'kernel_integral_rank':len(order)-n,'four_simplex_generation':'HNF of relative 4-boundaries exactly equals the explicitly parametrized integral kernel, not just its Q-span.',
            'red_blue_intersection_rank_examples':splitresults,'seven_lattice_equality_checks':True,
            'six_vertex_exact_orthogonal_projector_rank':int(P.rank())}

print(json.dumps({'arithmetic':[arithmetic(m) for m in range(4,13)],'shared_tetrahedron_geometry':local_geometry(),'relative_integer_test':relative_test()},indent=2))
