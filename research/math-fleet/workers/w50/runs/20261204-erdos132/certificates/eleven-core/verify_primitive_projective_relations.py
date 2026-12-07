"""Check each of the 656 explicit integer identities for the primitive length coordinates."""
import itertools
import json
from pathlib import Path

directory=Path(__file__).resolve().parent
def read(name):
    return json.loads((directory/name).read_text())
roots={r['id']:r for r in read('saturated-four-distance-ideals.json')}
spectra={r['id']:r for r in read('exact-projective-fields.json') if r.get('fields')}
proofs=read('primitive-projective-relations.json')

def aplus(left,right,c=1):
    d=left.copy()
    for k,v in right.items():
        d[k]=d.get(k,0)+c*v
    return {k:v for k,v in d.items() if v}

def mtimes(left,right):
    out={}
    for m,x in left.items():
        for n,y in right.items():
            out[m+n]=out.get(m+n,0)+x*y
    return {k:v for k,v in out.items() if v}

def power(p,n):
    q={0:1}
    for _ in range(n):
        q=mtimes(q,p)
    return q

def check(record):
    r=roots[record['id']]
    spec=spectra[r['id']]
    k=r['k']
    Y={8**i:v for i,v in enumerate(spec['primitive_linear_form']) if v}
    first={1:1}
    def homogeneous(coeff,d):
        z={}
        for j,c in enumerate(coeff):
            z=aplus(z,mtimes(power(Y,j),power(first,d-j)),c)
        return z
    factors=[homogeneous(f['defining_factor'],len(f['modulus'])) for f in spec['fields']]
    expected={'spectrum':1}
    seen=set()
    for h in record['proofs']:
        tag,case=h['name'],h['caseIndex']
        assert (tag,case) not in seen
        seen.add((tag,case))
        degree=h['degree']
        if tag=='spectrum':
            assert case is None
            target={0:1}
            for f in factors:
                target=mtimes(target,f)
        else:
            assert case is not None
            i=int(tag.removeprefix('colour'))
            assert 1<=i<k
            fld=spec['fields'][case]
            L=fld['defining_factor'][-1]
            term=homogeneous([c*L**j for j,c in enumerate(fld['ratios'][i])],degree)
            target=aplus(term,mtimes({8**i:1},power(first,degree-1)),-fld['ratios'][0][0])
        target=mtimes(target,power(first,h['raise']))
        m=int(h['mult'])
        assert m>0
        target={i:v*m for i,v in target.items()}
        rhs={}
        for d,i,mon,scale in h['sum']:
            if d==0:
                assert case is not None and case==i
                base=factors[i]
            else:
                name=['','linear','quadratic','cubic'][d]
                row=r[name][i]
                basis=[sum(8**j for j in p) for p in itertools.combinations_with_replacement(range(k),d)]
                base={j:int(c) for j,c in zip(basis,row,strict=True)}
            rhs=aplus(rhs,mtimes({mon:1},base),int(scale))
        assert target==rhs,(r['id'],tag,case)
    assert seen=={('spectrum',None)}|{(f'colour{i}',j) for j in range(len(factors)) for i in range(1,k)}
    return len(seen)

assert {r['id'] for r in proofs}==set(spectra) and len(proofs)==len(spectra)
print(json.dumps({'finite_cores':len(proofs),'integer_coordinate_identities':sum(map(check,proofs))},sort_keys=True))
