"""Reconstruct the quartic matrix by evaluating on lines and interpolating."""
import hashlib
import json
from itertools import product
from pathlib import Path
import sympy as sp

root = Path(__file__).resolve().parent
weights = json.loads((root / 'planar-combinations.json').read_bytes())
quad_nodes = [-3, -1, 0, 2, 4]
vandermonde = sp.Matrix([[u**k for k in range(5)] for u in quad_nodes])
interpolate = vandermonde.inv()

def product_map(C,u,v):
    return tuple(sum(C[i+j+k] * u[j] * v[k] for j,k in product(range(2),repeat=2))
                 for i in range(2))

def obstruction(C,row,slot,u):
    h=(1,u)
    def jet(v):
        return tuple(v[row] if i==slot else 0 for i in range(4))
    k=product_map(C,h,h)
    v=product_map(jet(h),h,h)
    x,y,z=product_map(C,h,v),product_map(jet(k),h,h),product_map(jet(h),h,k)
    return tuple(2*a+5*b-4*c for a,b,c in zip(x,y,z))

def symbol_basis(column):
    C=[int(i==column) for i in range(4)]
    M=sp.zeros(10,8)
    for a,s in product(range(2),range(4)):
        samples=[obstruction(C,a,s,u) for u in quad_nodes]
        for r in range(2):
            coefficients=interpolate*sp.Matrix([sample[r] for sample in samples])
            assert all(sp.denom(x)==1 for x in coefficients)
            assert all(sum(coefficients[k]*t**k for k in range(5))==obstruction(C,a,s,t)[r]
                       for t in (1,3,7))
            for k in range(5): M[5*r+k,4*a+s]=coefficients[k]
    return M

basis=[symbol_basis(i) for i in range(4)]
def symbol(C):
    return sum((x*m for x,m in zip(C,basis)),sp.zeros(10,8))
def det(M,drop):
    I=[i for i in range(10) if i not in drop]
    return M.extract(I,range(8)).to_DM().det()
# Total degree is at most eight. A triangular interpolation lattice suffices:
# vanish on the row y=0, remove the factor y, and repeat on successive rows.
points=0
for iy in range(9):
    for ix in range(9-iy):
        x,y=ix-4,iy-3
        M=symbol((1-x,y,x,-y))
        for coeffs,target in zip(weights,[y,x*x-x]):
            lhs=sum(w['coefficient']*det(M,w['omitted_rows']) for w in coeffs['summands'])
            assert lhs==coeffs['scale']*target
        assert det(symbol((x,y,-x,-y)),[8,9])==10368*(x*x+y*y)**3*(21*x*x+5*y*y)
        points+=1
for C,j,d,dropped,want in [((1,0,0,0),(0,0,0,0,0,0,0,1),1,(4,8),5040),
                             ((0,0,1,0),(-2,0,-4,0,0,-1,0,8),0,(5,6),16320)]:
    M=symbol(C)
    assert M.rank()==7 and M*sp.Matrix(j)==sp.zeros(10,1)
    D=symbol(j[4*d:4*d+4])
    # A minor restricted to this affine line has degree <=8. Recover its linear coefficient.
    ts=list(range(-4,5))
    V=sp.Matrix([[t**i for i in range(9)] for t in ts])
    coefficients=V.inv()*sp.Matrix([det(M+t*D,dropped) for t in ts])
    assert coefficients[1]==want
print(json.dumps({'result':'verified','degree_bound':8,'triangular_nodes':points,
      'directional_minor_derivatives':[5040,16320],'sympy':sp.__version__,
      'generator_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
      'combinations_sha256':hashlib.sha256((root/'planar-combinations.json').read_bytes()).hexdigest()},indent=2))
