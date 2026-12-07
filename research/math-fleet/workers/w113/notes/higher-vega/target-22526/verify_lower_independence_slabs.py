"""Reconstruct the original cone section and verify every physical polarization."""
import argparse
import hashlib
import json
from fractions import Fraction
from math import gcd
from pathlib import Path

from verify_strict_joins import adjacent

HERE = Path(__file__).resolve().parent
OWNER = 668

def bits(mask, i):
    return (mask >> i) & 1

def clipped_generators(p, numerator, denominator, extra=()):
    sites = p["sites"]
    vertices = [tuple(v) for v in p["extremeRays"]]
    n = len(sites)
    neighborhood = [sum(1 << j for j, k in enumerate(sites) if adjacent(v, k))
                    for v in sites]
    independent = [m for m in range(1 << n)
                   if all(not bits(m, i) or not m & neighborhood[i] for i in range(n))]
    maximal = [m for m in independent if all(bits(m,i) or m & neighborhood[i] for i in range(n))]
    flag = p["flag"]
    allowed = [m for m in independent if not m & ~flag]
    maximal_allowed = [m for m in allowed if not any(m!=q and not m & ~q for q in allowed)]
    rows = [[int(i == j) for i in range(n)] for j in range(n)]
    rows += [[2-5*bits(m,i) for i in range(n)] for m in maximal]
    rows += [[bits(OWNER,i)-bits(m,i) for i in range(n)] for m in maximal if m!=OWNER]
    rows += [[(1 if bits(flag,j) else -1) *
              (10*bits(OWNER,i)-3-5*bits(neighborhood[j] & OWNER,i)) for i in range(n)]
             for j in range(n) if not bits(OWNER,j)]
    rows += [[1-2*bits(OWNER|m,i) for i in range(n)] for m in maximal_allowed]
    cut = [numerator - denominator*bits(OWNER,i) for i in range(n)]
    for form in [cut,*extra]:
        assert len(form)==n and all(type(x) is int for x in form)
        vertices=clip_one(vertices,rows,form,n)
        rows.append(form)
    return vertices,neighborhood

def clip_one(vertices,rows,cut,n):
    masks = [0]*len(vertices)
    incidence = [0]*len(rows)
    for j,row in enumerate(rows):
        for i,v in enumerate(vertices):
            value = sum(a*b for a,b in zip(row,v))
            assert value>=0
            if not value:
                masks[i] |= 1 << j
                incidence[j] |= 1 << i
    signed = [sum(a*b for a,b in zip(cut,v)) for v in vertices]
    pos = [i for i,v in enumerate(signed) if v>0]
    neg = [i for i,v in enumerate(signed) if v<0]
    all_vertices = (1 << len(vertices))-1
    accepted = {v for v,h in zip(vertices,signed) if h>=0}
    edges = {}
    for i in pos:
        for j in neg:
            common = masks[i] & masks[j]
            if common.bit_count() < n-2:
                continue
            if common not in edges:
                # The shared active original faces define the minimal common face.
                # A two-ray face is exactly an edge of the normalized polytope.
                left,along = common,all_vertices
                while left:
                    bit=left & -left
                    along &= incidence[bit.bit_length()-1]
                    left ^= bit
                edges[common] = along.bit_count()==2
            if not edges[common]:
                continue
            new = [signed[i]*b-signed[j]*a for a,b in zip(vertices[i],vertices[j])]
            factor = gcd(*new)
            accepted.add(tuple(x//factor for x in new))
    return sorted(accepted)

def verify(p,packet):
    import numpy as np
    vertices,nb = clipped_generators(p,packet['numerator'],packet['denominator'],packet.get('extra',[]))
    assert len(vertices)==packet['rays'] and p['flag']==packet['flag']
    assert packet['numerator']*5<=2*packet['denominator']
    V = np.array(vertices,dtype=np.int64)
    S = V.sum(axis=1)
    n=len(p['sites'])
    adj=np.array([[bits(m,j) for j in range(n)] for m in nb],dtype=np.int64)
    lottery=packet['lottery']
    total=sum(item[0] for item in lottery)
    mx=max(map(int,S))
    # Checked with arbitrary-precision Python integers before using fixed-width arithmetic.
    assert 4*n*n*mx**2*total < (1<<63)
    assert 8*mx**2*total < (1<<63)
    cost=np.zeros((len(V),len(V)),dtype=np.int64)
    def fill(order):
        assert sorted(order)==list(range(n))
        Y=np.zeros_like(V)
        remainder=S.copy()
        for j in order:
            Y[:,j]=np.minimum(remainder,2*V[:,j])
            remainder-=Y[:,j]
        assert not np.any(remainder) and np.all(Y>=0) and np.all(Y<=2*V)
        return Y
    for record in lottery:
        assert len(record) in (2,4)
        weight,order=record[:2]
        assert type(weight) is int and weight>0
        Y=fill(order)
        if len(record)==4:
            alternate,tolerance=record[2:]
            assert type(tolerance) is int and 0<=tolerance<=100
            Z=fill(alternate)
            # 50 times the unordered self energy equals 25 yᵀAdj y/(4 S²).
            # Switch when the alternate improves its value by more than tolerance/100.
            assert 2500*n*n*4*mx**2 < 1<<63
            diff=(Y@adj*Y).sum(axis=1)-(Z@adj*Z).sum(axis=1)
            choose=2500*diff>4*tolerance*S*S
            Y=np.where(choose[:,None],Z,Y)
        cost+=weight*(Y @ adj @ Y.T)
    den = 8*total*S[:,None]*S[None,:]
    bound=Fraction(packet['upper'])
    assert 0<=bound<Fraction(1,50)
    b,d=bound.numerator,bound.denominator
    # Maximal ratio and all comparisons use integers, including when multiplication
    # by the claimed rational's denominator takes the product above 64 bits.
    if max(map(int,cost.max(axis=1)))*d<1<<63 and max(map(int,den.max(axis=1)))*b<1<<63:
        assert np.all(d*cost <= b*den) and np.any(d*cost == b*den)
    else:
        hit=False
        for E,D in zip(cost,den):
            for e,x in zip(E,D):
                gap=b*int(x)-d*int(e)
                assert gap>=0
                hit=hit or gap==0
        assert hit
    raw=json.dumps(vertices,separators=(',',':')).encode()
    return {'flag':p['flag'],'independence_cap':str(Fraction(packet['numerator'],packet['denominator'])),
      'original_generators':len(p['extremeRays']),'clipped_generators':len(V),'generator_sha256':hashlib.sha256(raw).hexdigest(),
      'selector_orderings':len(lottery),'exact_polarizations':len(V)*(len(V)+1)//2,'max_unordered_control':str(bound)}
if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('packet',nargs='?',default=str(HERE/'lower-independence-slab-policies.json'))
    options=parser.parse_args()
    out=[]
    for packet in json.loads(Path(options.packet).read_text()):
        p=json.loads((HERE/('sharp-joins-'+str(packet['flag'])+'.json')).read_text())
        out.append(verify(p,packet))
    print(json.dumps(out,indent=2))
