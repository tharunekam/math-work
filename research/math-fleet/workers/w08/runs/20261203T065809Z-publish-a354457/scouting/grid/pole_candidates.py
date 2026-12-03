import itertools
import json
import math
from fractions import Fraction
from pathlib import Path
from projective import square

def det(x,y):
    return x[0]*y[1]-x[1]*y[0]

def normalize(x):
    a,b=x
    g=math.gcd(a,b)
    return (1,0) if b==0 else (a//g,b//g) if b>0 else (-a//g,-b//g)

def candidates(coords):
    # Enumerate every pole whose position relative to some ordered source triple
    # has reduced height <=4. Taking all six cross-ratio permutations lets us
    # visit each unordered source triple only once.
    vals={Fraction(a,b) for a in range(-4,5) for b in range(1,5)}-{0,1}
    orbit={q for z in vals for q in (z,1/z,1-z,1/(1-z),z/(z-1),(z-1)/z)}
    poles=set(coords)
    for x,y,z in itertools.combinations(coords,3):
        # Parameter t det(P,x) det(y,z) / [det(P,z) det(y,x)]
        # is 0,1,infinity at x,y,z.
        a=det(y,z);b=det(y,x)
        for f in orbit:
            poles.add(normalize((a*f.denominator*x[0]-b*f.numerator*z[0],
                                 a*f.denominator*x[1]-b*f.numerator*z[1])))
    return poles

def search(grid, local):
    pts=[(v,1) for v in grid['signed_labels'][:-1]]+[(1,0)]
    D=[[det(a,b) for b in pts] for a in pts]
    conditions=[]
    for idx in local['unexcluded']:
        left,right=grid['passing_partitions'][idx]
        i=next(j for j in left if j not in right)
        k=next(j for j in right if j not in left)
        base=D[i][k]
        tests=[(j,i,base*D[j][k]) for j in left if i!=j]
        tests += [(j,k,base*D[i][j]) for j in right if k!=j]
        conditions.append((idx,set(left+right),tests))
    found=[]
    poles=candidates(pts)
    for p in poles:
        L=[det(z,p) for z in pts]
        zero=set(j for j in range(len(L)) if L[j]==0)
        for idx,s,tests in conditions:
            if not (zero&s) and all(square(c*L[a]*L[b]) for a,b,c in tests):
                found.append([idx,list(p)])
    return {'id':grid['id'],'distinct_poles':len(poles),'unexcluded_partitions':len(conditions),'found':found}

if __name__=='__main__':
    a=json.loads(Path('projective-grids.json').read_text());b=json.loads(Path('projective-local-certificates.json').read_text())
    out=[search(x,y) for x,y in zip(a,b)]
    Path('projective-bounded-poles.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
    print('poles',sum(x['distinct_poles'] for x in out),'pairs',sum(x['distinct_poles']*x['unexcluded_partitions'] for x in out),'found',[(x['id'],x['found']) for x in out if x['found']])
