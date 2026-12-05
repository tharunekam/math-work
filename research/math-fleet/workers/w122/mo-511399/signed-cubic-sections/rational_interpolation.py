"""Build exact rational interpolants through Sadowski's six marked points."""
from itertools import combinations, product
from math import prod
import json
from conic_sections import P, root, vec, mult
from conic_divisors import g0

ONE = P([1])
ZERO = P([])
TYPES = [(1,1),(4,1),(2,2),(2,1),(3,1),(3,2)]

def normalize(coefficients):
    common = ZERO
    for coefficient in coefficients:
        common = common.gcd(coefficient)
    return [a//common for a in coefficients] if common else coefficients

def value(polynomial, point):
    out = ZERO
    for coefficient in reversed(polynomial):
        out = out*point+coefficient
    return out

def subtract(A,B):
    return [(A[i] if i<len(A) else ZERO)-(B[i] if i<len(B) else ZERO)
            for i in range(max(len(A),len(B)))]

def divide_mark(poly, mark):
    out = [ZERO]*(len(poly)-1)
    out[-1] = poly[-1]
    for j in range(len(out)-2,-1,-1):
        out[j] = poly[j+1]+out[j+1]*mark
    assert poly[0]+out[0]*mark==0
    return out

def nullvector(rows,e):
    if e==1:
        a,b=rows[0]
        out=[-b,a]
    else:
        a,b=rows
        out=[a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]]
    if not any(out):
        row=next((r for r in rows if any(r)),None)
        out=[ONE]+[ZERO]*e
        if row is not None:
            i=next(i for i,c in enumerate(row) if c)
            j=(i+1)%len(row)
            out=[ZERO]*(e+1);out[i]=-row[j];out[j]=row[i]
    out=normalize(out)
    assert any(out) and all(sum((p*q for p,q in zip(out,r)),start=ZERO)==0 for r in rows)
    return out

def setup(fam,marks):
    A=list(map(P,fam['coefficients']));C=P(fam['coefficient_denominator'])
    D=P(fam['input_denominator']);E=P(fam['ordinate_denominator'])
    ns=[P(fam['inputs'][i]) for i in marks];ys=[P(fam['ordinates'][i]) for i in marks]
    delta=prod((b-a for a,b in combinations(ns,2)),start=ONE)
    numerators=[]
    for i,x in enumerate(ns):
        basis=[ONE];den=ONE
        for j,z in enumerate(ns):
            if j!=i:
                basis=mult(basis,[-z,ONE]);den*=x-z
        assert delta%den==0
        numerators.append([y*ys[i]*(delta//den) for y in basis])
    surface=[(E*delta)**2]
    for a in A:surface=mult(surface,[C*D,a])
    return ns,numerators,surface,(C*D)**3,D

def residual(data,d,e,signs):
    ns,basis,surface,c3,D=data
    rows=[]
    for h in range(d+1,len(ns)):
        rows.append(normalize([sum((s*b[h]*x**j for s,b,x in zip(signs,basis,ns)),start=ZERO)
                               for j in range(e+1)]))
    Q=nullvector(rows,e)
    weights=[value(Q,x) for x in ns]
    Pnum=[sum((s*b[j]*w for s,b,w in zip(signs,basis,weights)),start=ZERO) for j in range(len(ns))]
    assert not any(Pnum[d+1:])
    raw=subtract([c3*v for v in mult(Pnum[:d+1],Pnum[:d+1])],mult(mult(Q,Q),surface))
    for mark in ns:raw=divide_mark(raw,mark)
    H=normalize([h*D**j for j,h in enumerate(raw)])
    while H and not H[-1]:H.pop()
    assert H and len(H)<=3
    return H,not all(weights)

def remove_prescribed(H,f):
    marks=[(P(v),P(f['input_denominator'])) for v in f['inputs']]
    marks.extend([(-P(f['coefficient_denominator']),P(a)) for a in f['coefficients']])
    known=[]
    for j,(n,d) in enumerate(marks):
        while len(H)>1:
            val=sum((p*n**i*d**(len(H)-1-i) for i,p in enumerate(H)),start=ZERO)
            if val:break
            known.append(j)
            if len(H)==2:H=[ONE]
            else:H=normalize([H[1]*d+H[2]*n,H[2]*d])
    return H,known

def run():
    chart=json.loads((root/'five-conic-family.json').read_text())
    out=[]
    for d,e in TYPES:
        for ix in combinations(range(6),d+e+1):
            data=setup(chart,ix)
            for tail in product((1,-1),repeat=len(ix)-1):
                signs=(1,*tail);H,bp=residual(data,d,e,signs);K,known=remove_prescribed(H,chart)
                out.append(dict(degrees=[d,e],indices=ix,signs=signs,base_point=bp,
                                H=[vec(p) for p in H],K=[vec(p) for p in K],known=known))
    assert len(out)==456
    (root/'rational-interpolation.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
    print('Reconstructed',len(out),'rational interpolants with',sum(r['base_point'] for r in out),'base-point rows.')
if __name__=='__main__':run()
