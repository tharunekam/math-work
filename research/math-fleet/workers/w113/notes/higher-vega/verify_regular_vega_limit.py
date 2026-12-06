"""Exact piecewise-quadratic lower bound for one half of the regular Vega limit."""
from fractions import Fraction as F
from itertools import combinations, product
from collections import Counter
import json


def dot(v,w):return sum(a*b for a,b in zip(v,w))


def solve(matrix, rhs):
    """Return the unique rational solution, or None if the matrix is singular."""
    a=[list(map(F,row))+[F(k)] for row,k in zip(matrix,rhs)]
    n=len(a)
    for j in range(n):
        h=next((i for i in range(j,n) if a[i][j]),None)
        if h is None:return None
        a[j],a[h]=a[h],a[j]
        v=a[j][j]
        a[j][j:]=[x/v for x in a[j][j:]]
        for i in range(n):
            if i==j or not a[i][j]:continue
            t=a[i][j]
            a[i][j:]=[x-t*y for x,y in zip(a[i][j:],a[j][j:])]
    return tuple(row[-1] for row in a)


EYE=[tuple(int(i==j) for j in range(3)) for i in range(3)]
PAIRS=[(0,1),(1,2),(2,0)]
ZERO=(0,0,0)


def coefficients(fun):
    b=fun(ZERO)
    lin=[]
    h=[[0]*3 for _ in range(3)]
    for i,v in enumerate(EYE):
        plus=fun(v)
        minus=fun(tuple(-k for k in v))
        lin.append((plus-minus)//2)
        h[i][i]=plus+minus-2*b
        assert 2*lin[i]==plus-minus
        for j in range(i):
            x=tuple(vv+ww for vv,ww in zip(v,EYE[j]))
            h[i][j]=h[j][i]=fun(x)-plus-fun(EYE[j])+b
    return h,lin


def domain(bits,on):
    k=sum(bits)
    rows=[]
    for e in EYE:rows.extend([(e,2),(tuple(-v for v in e),0)])
    rows.extend([((1,1,1),9-2*k),((-1,-1,-1),2*k-7)])
    for active,(i,j) in zip(on,PAIRS):
        sign=-1 if active else 1
        rows.append((tuple(sign*int(l in (i,j)) for l in range(3)),2*sign))
    return rows


def cost(bits,on,x):
    r=(9-2*sum(bits)-sum(x),)+tuple(2*b for b in bits)
    pairs=sum((x[i]+x[j]-2)**2 for ok,(i,j) in zip(on,PAIRS) if ok)
    cross=2*sum(v*(r[i]+r[i+3]) for i,v in enumerate(x))
    ring=2*sum(v*r[(i+1)%6] for i,v in enumerate(r))
    return pairs+cross+ring


def search_cell(bits,on):
    rows=domain(bits,on)
    # Intersect triples of planes. For a bounded polytope the vertices
    # determine emptiness, and also exactly which sets of planes meet in a face.
    vertices={}
    for triple in combinations(range(len(rows)),3):
        m=[rows[j] for j in triple]
        x=solve([r for r,t in m],[t for r,t in m])
        if x is None or x in vertices or any(dot(r,x)>t for r,t in rows):continue
        vertices[x]=tuple(j for j,(r,t) in enumerate(rows) if dot(r,x)==t)
    if not vertices:return None,0,0
    best=min(cost(bits,on,x) for x in vertices)
    faces={()}
    for active in vertices.values():
        for dim in (1,2):faces.update(combinations(active,dim))
    h,l=coefficients(lambda x:cost(bits,on,x))
    checks=0
    for ids in faces:
        m=[rows[j] for j in ids]
        norm=[r for r,t in m]
        A=[row+[r[i] for r in norm] for i,row in enumerate(h)]
        A.extend([list(r)+[0]*len(ids) for r in norm])
        b=[-v for v in l]+[t for r,t in m]
        sol=solve(A,b)
        if sol is None:continue
        x=sol[:3]
        if any(dot(r,x)>t for r,t in rows):continue
        checks+=1
        best=min(best,cost(bits,on,x))
    return best,len(vertices),checks


def main():
    per={}
    cells=vertices=stationary=0
    for bits in product(range(2),repeat=5):
        values=[]
        for on in product(range(2),repeat=3):
            val,v,s=search_cell(bits,on)
            if val is not None:
                cells+=1; vertices+=v;stationary+=s;values.append(val)
        if values:per["".join(map(str,bits))]=str(min(values))
    assert min(map(F,per.values()))==12 and all(F(x)>=12 for x in per.values())
    print(json.dumps({"feasible_exterior_masks":len(per),"nonempty_cells":cells,
        "vertices_with_multiplicity":vertices,"isolated_stationary_points_with_multiplicity":stationary,
        "minimum_eight_times_unnormalized_energy":12,"normalized_limit":"1/54",
        "minimum_by_five_fixed_ring_indicators":per},sort_keys=True))


if __name__=="__main__":main()
