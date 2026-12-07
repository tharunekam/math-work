"""Reconstruct clipped weight polytopes, then certify physical selectors by integer polarization."""
from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path
import numpy as np
from verify_lower_independence_slabs import clipped_generators
from verify_deficient_cover import read, PINS

HERE = Path(__file__).resolve().parent

def verify(name):
    packet=read(name)
    flag=packet['flag']
    graphs=read(f'sharp-joins-{flag}.json',PINS[flag])
    masks=packet['groups']
    cuts=[[19-115*int(bool(mask & (1<<i))) for i in range(12)] for mask in masks]
    rays, adjacency=clipped_generators(graphs,-19,-50,cuts)
    V=np.asarray(rays,dtype=np.int64)
    S=np.sum(V,axis=1)
    m,n=V.shape
    assert m==packet['rays'] and n==12 and packet['comparisons']==m*(m+1)//2
    A=np.array([[(row>>i)&1 for i in range(n)] for row in adjacency])
    assert not np.any(A-A.T) and np.trace(A)==0
    W=sum(r[0] for r in packet['lottery'])
    Smax=int(S.max())
    assert 2500*Smax**2 < 2**63 and 50*W*Smax**2<2**63
    def rule(order):
        assert sorted(order)==list(range(n))
        capacity=2*V[:,order]
        prefix=capacity.cumsum(axis=1)-capacity
        chosen=np.minimum(capacity,np.maximum(0,S[:,None]-prefix))
        return chosen[:,np.argsort(order)]
    polys=[]
    for weight,first,second,tolerance in packet['lottery']:
        assert type(weight) is int and weight>0 and type(tolerance) is int and 0<=tolerance<=100
        y,z=rule(first),rule(second)
        ey=(y*(y@A)).sum(axis=1)
        ez=(z*(z@A)).sum(axis=1)
        chosen=np.where((2500*(ey-ez)>4*tolerance*S**2)[:,None],z,y)
        assert np.all((0<=chosen)&(chosen<=2*V)) and np.array_equal(chosen.sum(axis=1),S)
        polys.append((weight,chosen,chosen@A))
    gap=None
    comparisons=0
    for a in range(0,m,48):
        limit=min(a+48,m)
        E=sum(w*(y[a:limit]@neighbors[a:].T) for w,y,neighbors in polys)
        D=8*W*S[a:limit,None]*S[None,a:]
        slack=D-50*E
        for row in range(limit-a):
            v=int(slack[row,row:].min())
            gap=v if gap is None else min(gap,v)
            comparisons+=m-(a+row)
        assert np.all(E>=0)
    assert gap==packet['gap'] and comparisons==packet['comparisons'] and gap>0
    bound=Fraction(8*W*Smax**2-gap,50*8*W*Smax**2)
    assert bound==Fraction(packet['conservative_upper'])<Fraction(1,50)
    alphas=[Fraction(sum(v[i] for i in range(n) if 668 & (1<<i)),sum(v)) for v in rays]
    return {'flag':flag,'class_masks':masks,'source_sha256':PINS[flag],
            'generator_sha256':sha256(json.dumps(rays,separators=(',',':')).encode()).hexdigest(),
            'normalized_alpha_range':[str(min(alphas)),str(max(alphas))],
            'vertices':m,'original_half_selector_tables':len(polys),'total_integer_weight':W,
            'max_ray_mass':Smax,'exact_unordered_polarizations':comparisons,
            'least_integer_slack':gap,'strict_conservative_upper':str(bound)}

if __name__=='__main__':
    print(json.dumps([verify(p.name) for p in sorted(HERE.glob('high-price-*.json'))],indent=2))
