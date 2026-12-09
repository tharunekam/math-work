"""Check the rank-one symbol coefficient equations by direct ordered tensor contractions.

The tensor bases are exhaustive for dimensions 2, 3 and 4. The simplex grid
in v has total degree three, and four distinct values of s determine P/s.
"""
from itertools import combinations_with_replacement, permutations, product
from pathlib import Path
import hashlib
import json

def add(x, y):
    return tuple(a+b for a,b in zip(x,y))
def mul(k, x):
    return tuple(k*a for a in x)
def dot(x, y):
    return sum(a*b for a,b in zip(x,y))

class Cubic:
    def __init__(self, dim, triple):
        self.dim = dim
        self.indices = sorted(set(permutations(triple)))
    def pair(self, x, y):
        result = [0]*self.dim
        for i,j,k in self.indices:
            result[i] += x[j]*y[k]
        return tuple(result)

def quotient(C, D, s, v):
    """Evaluate P_C(e* ⊗ D)(s e + v)/s from the three original products."""
    h = (s, *v)
    k = C.pair(h,h)
    u = D.pair(h,h)
    p = add(add(mul(2*s,C.pair(h,u)),mul(5*k[0],u)),mul(-4*s,D.pair(h,k)))
    assert all(x % s == 0 for x in p)
    return tuple(x//s for x in p)

def coefficients(vals):
    """Ordinary polynomial coefficients, constant first, from inputs 1 through 4."""
    cols = []
    for v1,v2,v3,v4 in zip(*vals):
        t3 = v4 - 3*v3 + 3*v2 - v1
        assert t3 % 6 == 0
        c3 = t3//6
        t2 = v3 - 2*v2 + v1 - 12*c3
        assert t2 % 2 == 0
        c2 = t2//2
        c1 = v2-v1-7*c3-3*c2
        cols.append((v1-c1-c2-c3,c1,c2,c3))
    return list(zip(*cols))

def audit(dim):
    e = (1,)+(0,)*(dim-1)
    basis = list(combinations_with_replacement(range(dim),3))
    # Every recorded coefficient has spatial v-degree <=3. A polynomial of
    # total degree <=3 is determined by integer nodes with nonnegative sum <=3.
    grid = [v for v in product(range(4),repeat=dim-1) if sum(v)<=3]
    cases = {'q_branch':0,'general_top_rows':0,'reduced_rows':0,'constant_row':0}
    for ct,dt in product(basis,repeat=2):
        C,D = Cubic(dim,ct),Cubic(dim,dt)
        a,*b = C.pair(e,e)
        alpha,*beta = D.pair(e,e)
        nce, nde = ct.count(0),dt.count(0)
        if nce == 1 and nde < 2:
            continue
        for v in grid:
            fullv = (0,*v)
            coeff = coefficients([quotient(C,D,s,v) for s in range(1,5)])
            c0,c1,c2,c3 = coeff
            if nde >= 2:
                q = C.pair(fullv,fullv)[0]
                assert c0[0] == 6*q*dot(beta,v)
                if nde == 3:
                    assert c1[0] == alpha*q
                cases['q_branch']+=1
            if nce == 1:
                continue
            bv,betav = dot(b,v),dot(beta,v)
            def H(w):
                return D.pair(e,(0,*w))[1:]
            def T(w,z):
                return C.pair((0,*w),(0,*z))[1:]
            def U(w,z):
                return D.pair((0,*w),(0,*z))[1:]
            Hv = H(v)
            assert c3[0] == 3*a*alpha-2*dot(b,beta)
            assert c2[0] == 10*a*betav+4*alpha*bv
            assert c3[1:] == add(add(mul(2*alpha,b),mul(a,beta)),mul(-4,H(b)))
            assert c2[1:] == add(add(add(mul(4*betav,b),mul(2*bv,beta)),mul(2,T(v,beta))),
                                 add(mul(6*a,Hv),mul(-4,U(v,b))))
            cases['general_top_rows']+=1
            if nde <= 1:
                Hvv = dot(Hv,v)
                assert c1[0] == 7*a*Hvv+2*dot(b,U(v,v))
                assert c1[1:] == add(add(mul(2*Hvv,b),mul(4,T(v,Hv))),
                                     add(mul(5*a,U(v,v)),add(mul(12*bv,Hv),mul(-4,H(T(v,v))))))
                cases['reduced_rows']+=1
            if nde == 0:
                expected = add(T(v,U(v,v)),add(mul(5*bv,U(v,v)),mul(-2,U(v,T(v,v)))))
                assert c0[1:] == mul(2,expected)
                cases['constant_row']+=1
    return {'dimension':dim,'cubic_basis':len(basis),'simplex_grid':len(grid),'matrix_tests':cases}

def projected_row_tests(dim):
    """Test the last constant-row contraction and the coefficient linear in t."""
    # Here dim is the dimension of W before taking the perpendicular to b.
    e = (1,)+(0,)*(dim-1)
    b = mul(2,e)
    basis = list(combinations_with_replacement(range(dim),3))
    u_basis = [t for t in basis if 0 not in t]
    ws = [(0,*v) for v in product(range(4),repeat=dim-1) if sum(v)<=3]
    count = 0
    def proj(x):
        return (0,*x[1:])
    for tt,ut in product(basis,u_basis):
        T,U = Cubic(dim,tt).pair,Cubic(dim,ut).pair
        def residual(v):
            uvv=U(v,v)
            return add(T(v,uvv),add(mul(5*dot(b,v),uvv),mul(-2,U(v,T(v,v)))))
        for w in ws:
            Aw = proj(T(b,w))
            uww = U(w,w)
            assert dot(b,residual(w)) == dot(Aw,uww)
            # U_b=0 makes residual(w+t*b) at most quadratic in t.
            odd_part = add(residual(add(w,b)),mul(-1,residual(add(w,mul(-1,b)))))
            right = add(proj(T(b,uww)),add(mul(5*dot(b,b),uww),mul(-4,U(w,Aw))))
            assert proj(odd_part) == mul(2,right)
            count += 1
    return {'dimension_of_W':dim,'basis_and_grid_cases':count}

if __name__=='__main__':
    result = {'checks':[audit(d) for d in (2,3,4)],'projected_row_tests':[projected_row_tests(d) for d in (2,3,4)],'method':'Exhaustive pairs of cubic basis tensors in the indicated linear coordinate slices. Ordered contractions of P are evaluated at s=1,2,3,4. The quotient is cubic and all tested v coefficients have degree at most three.','source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
    print(json.dumps(result,indent=2))
