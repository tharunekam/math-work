"""Exact subdivision proof for a missing-rank four-point Gram determinant.

Run from the repository root with SymPy and NumPy. Arrays use Python integers.
The only geometric inputs are W05's CP40 squared lengths and rank intervals.
"""
from collections import defaultdict
from functools import lru_cache
from importlib.util import module_from_spec, spec_from_file_location
from itertools import combinations, product
from math import comb, factorial
from pathlib import Path
import hashlib
import json

import numpy as np
import sympy as sp

W05 = Path("research/math-fleet/workers/w05/runs/20261203T2355Z-jsp000899")
T,R,U = BASIS = sp.symbols("t r u")
# t=x^2, r=y/x, U interpolates the unknown rank between ranks three and five.
INTERVALS = ((0,1,16),(2,5,2),(0,1,1))  # [a/d,b/d] on each coordinate
RANKS = (8,2,3,6,1,7,5)
ZERO_OPEN_BOUNDARIES = ((False,False),)*3

def checked(path,blob):
    raw = path.read_bytes()
    assert hashlib.sha1(f"blob {len(raw)}\0".encode()+raw).hexdigest() == blob
    return raw

def edge_key(i,j):
    return (i,j-i) if j-i<=6 else (j,13+i-j)

def gram(lengths):
    a,b,c,d,e,f = lengths
    h,i,j = a+b-d,a+c-e,b+c-f
    return 8*a*b*c+2*h*i*j-2*a*j*j-2*b*i*i-2*c*h*h

def monomial_invariants(p):
    coefficients = {}
    for (i,j), value in p.terms():
        assert (i+j)%2 == 0
        coefficients[((i+j)//2,j,0)] = value
    return sp.Poly.from_dict(coefficients,BASIS,domain=sp.ZZ)

@lru_cache(None)
def bernstein_matrix(n,a,b,d):
    """Map powers to a common positive multiple of their Bernstein coefficients."""
    matrix = np.zeros((n+1,n+1),dtype=object)
    for k in range(n+1):
        scale = factorial(n)//comb(n,k)
        for i in range(n+1):
            terms = sum(comb(i,j)*a**(i-j)*b**j*comb(n-i,k-j)
                        for j in range(max(0,k-n+i),min(k,i)+1))
            matrix[k,i] = scale*d**(n-i)*terms
    return matrix

def apply(matrix,array,axis):
    return np.moveaxis(np.tensordot(matrix,array,axes=(1,axis)),0,axis)

def bernstein(p):
    # All three independent variables are positive in the physical domain.
    _,remaining = p.terms_gcd()
    remaining = remaining.primitive()[1]
    degrees = tuple(map(int,remaining.degree_list()))
    coefficients = np.zeros(tuple(n+1 for n in degrees),dtype=object)
    for index,value in remaining.terms():
        coefficients[index] = int(value)
    for axis,(a,b,d) in enumerate(INTERVALS):
        coefficients = apply(bernstein_matrix(degrees[axis],a,b,d),coefficients,axis)
    return coefficients

@lru_cache(None)
def halves(n):
    """de Casteljau at 1/2, scaled by the positive integer 2^n."""
    left = np.zeros((n+1,n+1),dtype=object)
    right = left.copy()
    for k in range(n+1):
        for j in range(k+1):
            left[k,j] = (1<<(n-k))*comb(k,j)
        for j in range(n-k+1):
            right[k,k+j] = (1<<k)*comb(n-k,j)
    return left,right

def split(array,axis):
    degree = array.shape[axis]-1
    if degree == 0:
        return array,array
    return tuple(apply(matrix,array,axis) for matrix in halves(degree))

def strictly_positive(coefficients,included):
    # The Bernstein basis is positive in a face's relative interior. Each
    # face containing a newly introduced cutting plane must therefore keep at
    # least one positive coefficient. The original endpoints are excluded.
    if np.min(coefficients)<0 or np.max(coefficients)<=0:
        return False
    faces = [[slice(None)]+([0] if lo else [])+([-1] if hi else [])
             for lo,hi in included]
    return all(np.max(coefficients[face])>0 for face in product(*faces))

def exclude_factor(factor,inequalities):
    tree = []
    def walk(coefficients,conditions,level,included):
        if any(np.max(g)<=0 for g in conditions):
            tree.append("infeasible")
            return
        if strictly_positive(coefficients,included):
            tree.append("positive")
            return
        if strictly_positive(-coefficients,included):
            tree.append("negative")
            return
        assert level<10, "unresolved exact cell"
        axis = (0,1,0,1,2)[level%5]
        tree.append(("split",axis))
        children = split(coefficients,axis)
        bounds = [split(g,axis) for g in conditions]
        for side,child in enumerate(children):
            faces = list(included)
            lo,hi = faces[axis]
            faces[axis] = (lo,True) if side==0 else (True,hi)
            walk(child,[g[side] for g in bounds],level+1,faces)
    walk(bernstein(factor),inequalities,0,ZERO_OPEN_BOUNDARIES)
    return {"degrees":list(map(int,factor.degree_list())),"tree":tree}

def verify(row,quartet,audit):
    assert row["survivors"] == [list(RANKS)]
    x,y = audit.x,audit.y
    assert audit.H == {x:sp.Rational(1,4),y:sp.Rational(3,5)}
    groups = defaultdict(list)
    for e,form in audit.coordinate_lengths(tuple(row["J"]),row["mask"],row["word"]).items():
        groups[form].append(e)
    assert sum(map(len,groups.values()))==26 and len(groups)==len(RANKS)
    powers = tuple(max(abs(h[k]) for form in groups for h,w in form) for k in range(2))
    lengths = {}
    intervals = {}
    for i,j in combinations(range(13),2):
        a,b = edge_key(i,j)
        k = 2*(6*a+b-1)
        intervals[a,b] = tuple(map(int,row["ranks"][k:k+2]))
    for rank,(form,edges) in zip(RANKS,groups.items()):
        lengths[rank] = sum((w*audit.num(h,powers) for h,w in form),audit.Z)
        for e in edges:
            lo,hi = intervals[e]
            assert lo<=rank<=hi
            intervals[e]=(rank,rank)
    # Check the algebra giving 1<r<5/2 on the actual input.
    assert (lengths[2]-lengths[1]).as_expr()==sp.expand(4*(y-x)*(x+y)*(1+x*x)*(1+y*y))
    factor = -8*(x*y-x-y-1)*(x*y+x+y-1)*(2*x*x*y*y-x*x-2*x*y+y*y)
    assert (lengths[6]-lengths[5]).as_expr()==sp.expand(factor)
    # The first two parentheses are negative on the inherited open domain.
    # Thus r^2-2r-1<0 and r<1+sqrt(2)<5/2.
    assert audit.H[x]*audit.H[y]+audit.H[x]+audit.H[y]==1
    known={k:monomial_invariants(p) for k,p in lengths.items()}
    ranks=sorted(known)
    constraints=[bernstein(known[j]-known[i]) for i,j in zip(ranks,ranks[1:])]
    constraints.append(bernstein(sp.Poly(9-25*T*R*R,*BASIS)))
    known[4]=known[3]+sp.Poly(U,*BASIS)*(known[5]-known[3])
    options=[range(lo,hi+1) for i,j in combinations(quartet,2)
             for lo,hi in [intervals[edge_key(i,j)]]]
    certificates=[]
    for ranks in product(*options):
        d=gram([known[k] for k in ranks])
        constant,factors=d.factor_list()
        assert constant!=0 and factors
        cert=[{"multiplicity":int(power),**exclude_factor(f,constraints)} for f,power in factors]
        certificates.append({"ranks":ranks,"factors":cert})
    assert len(certificates)==2
    return {"word":row["word"],"marked":row["J"],"mask":row["mask"],"rank_assignment":RANKS,
            "quartet":quartet,"cases":certificates,"full_original_proved":False}

def main():
    path=W05/"resume_20261205/guarded_256_33/audit_256.py"
    checked(path,"c45d375119571d8437c64384377a27fd10604e4f")
    spec=spec_from_file_location("w05_audit",path)
    audit=module_from_spec(spec)
    spec.loader.exec_module(audit)
    source=W05/"resume_20261206/w05-hosted-47666021395-1/new-word-results40.json"
    rows=json.loads(checked(source,"50fed7264de8a6dd8985d4d4b846573fe3a55b0a"))
    row,=[r for r in rows if r["J"]==[0,1,4] and r["mask"]==19 and r["word"]=="0210200120120"]
    print(json.dumps(verify(row,(3,5,10,12),audit),indent=2))

if __name__=="__main__":
    main()
