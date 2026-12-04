"""Construct order-five contact conics at the 25 grid nodes for each k=5 ratio."""
from fractions import Fraction
from math import comb, gcd, lcm
from functools import reduce
import hashlib
import json

RATIOS = ((1,2),(1,3),(1,4),(1,6),(1,12),(2,3),(3,4))
POLY = (0,4,0,-5,0,1)


def monomials(degree):
    return [(i,s-i) for s in range(degree+1) for i in range(s+1)]


def translated_f(c):
    return [sum(POLY[j]*comb(j,i)*c**(j-i) for j in range(i,6)) for i in range(6)]


def integer_kernel_vector(rows):
    mat = [[Fraction(v) for v in row] for row in rows]
    pivots = []
    for col in range(len(mat[0])):
        r = len(pivots)
        piv = next((i for i in range(r,len(mat)) if mat[i][col]),None)
        if piv is None:
            continue
        mat[r],mat[piv] = mat[piv],mat[r]
        scale = mat[r][col]
        mat[r] = [v/scale for v in mat[r]]
        for i in range(len(mat)):
            if i==r or not mat[i][col]:
                continue
            scale = mat[i][col]
            mat[i] = [v-scale*w for v,w in zip(mat[i],mat[r])]
        pivots.append(col)
    free = next(i for i in range(len(mat[0])) if i not in pivots)
    vec = [Fraction(0)]*len(mat[0]); vec[free] = Fraction(1)
    for i,col in enumerate(pivots):
        vec[col] = -mat[i][free]
    scale = lcm(*(v.denominator for v in vec))
    vec = [int(scale*v) for v in vec]
    scale = reduce(gcd,vec)
    return [v//scale for v in vec]


def multiply(left,right):
    out = {}
    for (i,j),a in left.items():
        for (r,s),b in right.items():
            out[i+r,j+s] = out.get((i+r,j+s),0)+a*b
    return out


def at_node(a,b,c,d):
    curve = {(0,i):a*v for i,v in enumerate(translated_f(d)) if v}
    for i,v in enumerate(translated_f(c)):
        curve[i,0] = curve.get((i,0),0)-b*v
    H = monomials(2); U = monomials(3)
    rows = [[int((i,j)==h) for h in H]+[-curve.get((i-u,j-v),0) for u,v in U] for i,j in monomials(4)]
    coeffs = integer_kernel_vector(rows)
    h = dict(zip(H,coeffs[:len(H)])); mult = dict(zip(U,coeffs[len(H):]))
    assert any(h.values())
    product = multiply(curve,mult)
    assert all(h.get(ij,0)==product.get(ij,0) for ij in monomials(4))
    return {'a':a,'b':b,'c':c,'d':d,'h':list(h.values()),'u':list(mult.values())}


def main():
    rows = [at_node(a,b,c,d) for a,b in RATIOS for c in range(-2,3) for d in range(-2,3)]
    hmax = max(sum(abs(v) for v in row['h']) for row in rows)
    text = json.dumps(rows,separators=(',',':')).encode()
    print(json.dumps({'cases':len(rows),'contact_order':5,'max_conic_l1':hmax,
                      'rows_sha256':hashlib.sha256(text).hexdigest(),'rows':rows},indent=2))

if __name__=='__main__':
    main()
