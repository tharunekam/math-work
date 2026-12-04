"""Exact Picard presentation of the generic septics and of their sign quotients."""
from fractions import Fraction
from itertools import product
import json
import sympy as sp
from sympy.matrices.normalforms import smith_normal_form
from sympy.polys.domains import ZZ

nodes=list(product(range(-3,4),repeat=2))
def orbit(i,j):
    return max((i,j),(-i,-j))
orbits=sorted({orbit(i,j) for i,j in nodes if i or j})
assert len(orbits)==24
F=lambda X: X*(X**2-1)*(X**2-4)*(X**2-9)
x,z=sp.symbols("x z")
crit=sp.Poly(sp.resultant(sp.diff(F(x),x),F(x)-z,x),z)
assert crit.degree()==6 and crit.gcd(crit.diff()).degree()==0 and crit.eval(0)!=0

def invariants(rels):
    A=sp.Matrix(rels)
    smith=smith_normal_form(A,domain=ZZ)
    factors=[abs(smith[i,i])for i in range(min(smith.shape))if smith[i,i]]
    return dict(relations=A.rows,ambient=A.cols,relation_rank=len(factors),
                generic_picard_rank=A.cols-len(factors),jacobian_rank=A.cols-len(factors)-1,
                smith_factors=list(map(int,factors)),torsion_invariants=[int(v)for v in factors if v>1])

def plane():
    # H and the 49 exceptional divisors on the blowup of P2.
    def line(eq):return [1]+[-int(eq(i,j))for i,j in nodes]
    rs=[]
    for e in range(-3,4):rs.append(line(lambda i,j:j==e))
    for e in range(-3,4):rs.append(line(lambda i,j:i==e))
    rs.extend([line(lambda i,j:j==i),line(lambda i,j:j==-i)])
    M=sp.Matrix(rs)
    assert [sum(M[j,c]for j in range(7)) for c in range(M.cols)]==[7]+[-1]*49
    assert [sum(M[7+j,c]for j in range(7)) for c in range(M.cols)]==[7]+[-1]*49
    return invariants(rs)

def quotient():
    # Negative section O, ruling R, and 24 exceptional divisors on Bl_24(F2).
    def component(e,check):
        c=[0,1]if e==0 else [1,2]
        selected={orbit(i,j)for i,j in nodes if (i or j) and check(i,j)}
        return c+[-int(v in selected)for v in orbits]
    rs=[component(e,lambda i,j:j==e)for e in range(4)]
    rs += [component(e,lambda i,j:i==e)for e in range(4)]
    rs += [component(0,lambda i,j:j==i),component(0,lambda i,j:j==-i)]
    M=sp.Matrix(rs)
    f=[3,7]+[-1]*24
    assert [sum(M[j,c]for j in range(4))for c in range(M.cols)]==f
    assert [sum(M[j+4,c]for j in range(4))for c in range(M.cols)]==f
    # Project out R using the component of the x=0 line. A generator for
    # every class of positive degree can be subtracted using the marked O.
    assert rs[4][0:2]==[0,1]
    reduced=[[(r[0] if i==0 else r[i+1])-r[1]*(rs[4][0] if i==0 else rs[4][i+1])for i in range(25)]for r in rs]
    assert all(sum(row)==0 for row in reduced)
    # In the 24 point-difference generators E_i−O the coefficients are the
    # E_i coordinates of each degree-zero relation.
    A=sp.Matrix([row[1:]for row in reduced])
    result=invariants(rs)
    ma=smith_normal_form(A,domain=ZZ)
    gs=[int(abs(ma[i,i]))for i in range(min(ma.shape))if ma[i,i]]
    assert len(gs)==8 and gs==[1]*8
    rows=[0,1,2,3,5,6,8,9]
    pivots=[2,3,6,12,17,18,19,20]
    determinant=A.extract(rows,pivots).det()
    assert determinant==1
    free=[j for j in range(24)if j not in pivots]
    # Presentation coordinates map arbitrary integral grid differences to Z^16.
    image=sp.zeros(24,16)
    for j,k in enumerate(free):image[k,j]=1
    dep=-A.extract(rows,pivots).inv()*A.extract(rows,free)
    for j,k in enumerate(pivots):image[k,:]=dep[j,:]
    assert A*image==sp.zeros(10,16)
    # The pair of lines x+y=±1 becomes a single row-section of the ruling.
    # Use x+y=1 upstairs and push its seven intersections to the quotient.
    # A horizontal nonzero line y=1 gives a divisor of the same class.
    special=[]
    X=sp.symbols('X')
    for r in (Fraction(6),Fraction(5,2),Fraction(4,3)):
        p=sp.Poly(F(1-X)-r*F(X),X)
        mult=[0]*24; contacts=[]
        for i,j in nodes:
            if i+j!=1:continue
            e=0
            while p.eval(i)==0:
                p=p.exquo(sp.Poly(X-i,X));e+=1
            if e:
                contacts.append([i,j,e]);mult[orbits.index(orbit(i,j))]+=e
        assert p.degree()==0
        for i in range(-3,4):mult[orbits.index(orbit(i,1))]-=1
        V=list(sp.Matrix([mult])*image)
        assert any(V)
        special.append(dict(ratio=str(r),contacts=contacts,generic_basis_relation=V,
                            primitive_gcd=sp.gcd_list(V)))
    # Pairwise intersections on Bl_24(F2). Remove the line spanned by O
    # and the rank-nine vertical lattice to get the negative-definite part.
    I=sp.diag(-2,0,*([-1]*24));I[0,1]=I[1,0]=1
    vert=M.extract(M.T.rref()[1],range(26))
    section=sp.Matrix([[1,0]+[0]*24])
    trivial=vert.col_join(section)
    gram=trivial*I*trivial.T
    D=sp.Matrix([[-1,0]+[int(i==j)for i in range(24)]for j in free])
    proj=D-D*I*trivial.T*gram.inv()*trivial
    assert proj*I*trivial.T==sp.zeros(16,10)
    H=-proj*I*proj.T
    assert all(H[:j,:j].det()>0 for j in range(1,17))
    result.update(trivial_intersection_determinant=int(gram.det()),
                  projected_grid_gram_determinant=str(H.det()),
                  projected_grid_gram_denominator=int(sp.ilcm(*[v.q for v in H])),
                  explicit_integral_basis=[orbits[i]for i in free],unit_minor=int(determinant),
                  extra_specialized_relations=special,ordered_point_orbits=orbits,degree_zero_grid_relations=A.tolist(),grid_smith_factors=gs)
    return result
def default(o):return int(o)
if __name__=='__main__':
 print(json.dumps(dict(critical_values_polynomial=crit.all_coeffs(),plane=plane(),quotient=quotient()),default=default,indent=2))
