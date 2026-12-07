"""Exact finite-cluster incidence matrices, rank-one reconstruction, and bounded full rank examples."""
from fractions import Fraction
from itertools import combinations, product
import json
from math import gcd


def rank_basis(rows):
    pivot = {}
    originals = []
    for original in rows:
        row = list(map(Fraction, original))
        for i in sorted(pivot):
            multiplier = row[i]
            row = [a-multiplier*b for a,b in zip(row,pivot[i])]
        i = next((i for i,value in enumerate(row) if value),None)
        if i is not None:
            pivot[i] = [v/row[i] for v in row]
            originals.append(original)
    return originals


def det(matrix):
    if not matrix:
        return 1
    a = [list(map(Fraction,row)) for row in matrix]
    out = 1
    for i in range(len(a)):
        j = next((j for j in range(i,len(a)) if a[j][i]),None)
        if j is None:
            return 0
        if j!=i:
            a[i],a[j] = a[j],a[i]
            out = -out
        out *= a[i][i]
        for j in range(i+1,len(a)):
            c = a[j][i]/a[i][i]
            a[j] = [x-c*y for x,y in zip(a[j],a[i])]
    assert out.denominator==1
    return int(out)


def dot(x,y):
    return sum(a*b for a,b in zip(x,y))


def incidence(terms,exponents):
    p=len(exponents)
    limit=(sum(abs(c) for _,c in terms)-1).bit_length()
    ordered=sorted((dot(x,exponents),x,c) for x,c in terms)
    clusters=[]
    for total,x,c in ordered:
        if not clusters or total-clusters[-1][-1][0]>limit:
            clusters.append([])
        clusters[-1].append((total,x,c))
    rows=[]
    for block in clusters:
        minimum=block[0][0]
        assert sum(c << (total-minimum) for total,_,c in block)==0
        for (_,x,_),(_,y,_) in zip(block,block[1:]):
            row=tuple(a-b for a,b in zip(x,y))
            assert abs(dot(row,exponents))<=limit
            rows.append(row)
    return limit,rank_basis(rows),len(clusters)


def primitive(rows,p):
    w=[(-1)**i*det([r[:i]+r[i+1:] for r in rows]) for i in range(p)]
    g=0
    for x in w:
        g=gcd(g,x)
    return [x//g*(1 if w[0]>0 else -1) for x in w]


profiles=0
checks=0
clusters=0
for p in range(2,9):
    patterns=[list(range(1,p+1))] if p>=4 else []
    patterns += [[1]+list(range(1,p)),[1]*p]
    for w in patterns:
        for s in range(1,7):
            offsets=[(i*(s+2)+3*s)%(2*p+1)+i*(2*p+1) for i in range(p)]
            bucket={}
            for x in product((0,1),repeat=p):
                bucket.setdefault(dot(x,w),[]).append(x)
            terms=[]
            for group in bucket.values():
                for x,y in zip(group,group[1:]):
                    dx,dy=dot(x,offsets),dot(y,offsets)
                    terms.extend([(x,1 << max(0,dy-dx)),(y,-(1 << max(0,dx-dy)))])
            if not terms: continue
            L=(sum(abs(c) for _,c in terms)-1).bit_length()
            size=p**p*(L+1)
            exponents=[size*v+b for v,b in zip(w,offsets)]
            limit,rows,cl=incidence(terms,exponents)
            assert limit==L and len(rows)==p-1
            recovered=primitive(rows,p)
            assert recovered==w and max(recovered)**2<=(p-1)**(p-1)
            for i,j in product(range(p),repeat=2):
                assert (w[i]*exponents[j]-w[j]*exponents[i])**2<=w[i]**2*(p-1)**(p-1)*L**2
                checks+=1
            profiles+=1
            clusters+=cl

# The power threshold cannot simply be omitted. Independent unit coordinate
# rows from 2^e_i=2^e_i, with one copy supplied as an integer coefficient.
bounded=0
for p in range(1,9):
    exponents=list(range(1,p+1))
    terms=[]
    for i,e in enumerate(exponents):
        x=tuple(int(j==i) for j in range(p))
        terms.extend([(x,1),((0,)*p,-(1<<e))])
    L,rows,_=incidence(terms,exponents)
    assert len(rows)==p and min(exponents)**2<=p**p*L**2
    bounded+=1
print(json.dumps(dict(synthetic_positive_rank_one_profiles=profiles,all_anchor_coordinate_bounds=checks,
    verified_zero_clusters=clusters,synthetic_bounded_full_rank_examples=bounded,
    interpretation="Exact test fixtures for the matrix lemma; no example is asserted to be a moment collision."),indent=2))
