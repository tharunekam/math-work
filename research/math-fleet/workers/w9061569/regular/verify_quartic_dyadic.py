"""Test the mod-8 determinant on the invertible Fitting summand of a leave.

If B=cI-L on the integral zero-sum space admits a square root A, then
A commutes with B. On the finite free module over Z/8, the stabilized
image and kernel of a high power of B are complementary. The image U
is a free direct summand, B is invertible there and A preserves it.
Consequently det(B|U)=det(A|U)^2=1 mod 8. For a monic characteristic
polynomial P of B, factor P mod 2 as X^s R with R(0)=1. Hensel lifting
this coprime pair recovers the characteristic polynomial of U modulo
8 as the unique factor lifting R. The signed constant term gives the
unit determinant. Factorization can be repeated on any coprime
partition and to any power of 2. The implementation below lifts one
binary bit at a time using elementary polynomial arithmetic.

The example uses k=12 and a four-regular prescribed leave on 137
vertices. Its positive integer determinant on the zero-sum space is a
square, but the determinant on the invertible summand is 5 mod 8.
The elementary rational component-constant test also excludes this
example. The purpose here is to distinguish the modular test from the
single whole-space determinant test.
"""
from math import comb, prod, isqrt
import json


def multiply(f, g):
    ans = [0] * (len(f) + len(g) - 1)
    for i, a in enumerate(f):
        for j, b in enumerate(g):
            ans[i+j] += a*b
    return ans


def shifted_charpoly(poly, a):
    """Ascending coefficients of det(XI-(aI-L)) from the monic charpoly of L."""
    n = len(poly)-1
    return [(-1)**(n+j)*sum(poly[i]*comb(i,j)*a**(i-j) for i in range(j,n+1))
            for j in range(n+1)]


def unit_determinant(poly, modulus=8):
    """Return rank and determinant of the unit Fitting summand, modulo 2^s."""
    if modulus<2 or modulus & (modulus-1) or poly[-1]!=1:
        raise ValueError("expected a power of two and a monic polynomial")
    m=next(i for i,t in enumerate(poly) if t%2)
    u=[0]*m+[1]
    v=[t%2 for t in poly[m:]]
    precision=2
    while precision<modulus:
        current=multiply(u,v)
        assert all((a-b)%precision==0 for a,b in zip(poly,current))
        diff=[((a-b)//precision)%2 for a,b in zip(poly,current)]
        du=[]
        for i in range(m):
            du.append((diff[i]-sum(du[i-j]*v[j] for j in range(1,min(i,len(v)-1)+1)))%2)
        residual=multiply(du,v) if du else []
        dv=[(diff[i]-(residual[i] if i<len(residual) else 0))%2 for i in range(m,len(poly)-1)]
        assert len(dv)==len(v)-1
        for i,t in enumerate(du):u[i]+=precision*t
        for i,t in enumerate(dv):v[i]+=precision*t
        precision*=2
    assert all((a-b)%modulus==0 for a,b in zip(poly,multiply(u,v)))
    rank=len(v)-1
    return rank,((-1)**rank*v[0])%modulus

def graph(n, edges):
    m=[[0]*n for _ in range(n)]
    for i,j in edges:
        assert i!=j and not m[i][j]
        m[i][j]=m[j][i]=1
    assert all(sum(row)==4 for row in m)
    return m


def charpoly(matrix):
    """Ascending integer coefficients by Newton identities for traces."""
    n=len(matrix)
    mat=[[int(i==j) for j in range(n)] for i in range(n)]
    cols=list(zip(*matrix))
    traces=[0]
    descending=[1]
    for j in range(1,n+1):
        mat=[[sum(a*b for a,b in zip(row,col)) for col in cols] for row in mat]
        traces.append(sum(mat[i][i] for i in range(n)))
        s=sum(descending[h]*traces[j-h] for h in range(j))
        assert s%j==0
        descending.append(-s//j)
    return list(reversed(descending))


def verify():
    edges7=[(0,1),(0,2),(0,4),(0,6),(1,2),(1,3),(1,5),(2,4),(2,6),
            (3,4),(3,5),(3,6),(4,5),(5,6)]
    edges10=[(0,2),(0,4),(0,7),(0,9),(1,2),(1,5),(1,6),(1,7),(2,6),
             (2,8),(3,4),(3,5),(3,8),(3,9),(4,8),(4,9),(5,6),(5,7),
             (6,7),(8,9)]
    clique=[(i,j) for i in range(5) for j in range(i)]
    blocks=[(graph(7,edges7),1),(graph(10,edges10),1),(graph(5,clique),24)]
    k=12
    assert sum(len(m)*count for m,count in blocks)==k*(k-1)+5
    entire=1
    unit=1
    components=[]
    for mat,count in blocks:
        f=shifted_charpoly(charpoly(mat),k-1)
        det=f[0]*(-1)**len(mat)
        rank, residue=unit_determinant(f)
        entire *= det**count
        unit=unit*pow(residue,count,8)%8
        components.append((len(mat),count,rank,residue))
    # The quotient by the invariant sum-zero lattice has B-eigenvalue k-1-4.
    assert entire%7==0
    entire//=7
    unit=unit*pow(7,-1,8)%8
    assert isqrt(entire)**2==entire and unit==5
    return dict(components=components,order=137,degree=k,leave_degree=4,
                whole_determinant_root=str(isqrt(entire)),unit_determinant_mod8=unit)


if __name__ == "__main__":
    print(json.dumps(verify(),indent=2))
