"""Check the orbit formula, admissible shifts, and original small tower fields."""
from math import gcd, prod
import json

def finite(n, primitive):
    size=1<<n
    table=[1]*(size-1)
    for i in range(1,size-1):
        z=table[i-1]<<1
        table[i]=z^primitive if z&size else z
    assert len(set(table))==size-1 and (table[-1]<<1)^primitive==1
    log=[0]*size
    for i,v in enumerate(table):log[v]=i
    factors=[(1<<(1<<i))+1 for i in range(n.bit_length()-1)]
    assert prod(factors)==size-1
    frobs=[{pow(2,j,f) for j in range(n)} for f in factors]
    covered=set();accepted=[];checks=0
    for d in range(1,size):
        if d in covered or any(d%f not in allowed for f,allowed in zip(factors,frobs)):continue
        orbit={(d<<j)%(size-1) for j in range(n)}
        assert len(orbit)==n and not (orbit&covered)
        covered.update(orbit)
        values=[0]+[table[(log[x]*d)%(size-1)] for x in range(1,size)]
        counts=[0]*size
        for x in range(size):counts[values[x]^values[x^1]]+=1
        assert max(counts)>=4
        if max(counts)==4:accepted.append(d)
        checks+=size
    r=n.bit_length()-1
    assert len(covered)//n==1<<(r*(r-1)//2) and accepted==[min((-(1<<j))%(size-1) for j in range(n))]
    return dict(n=n,orbits=len(covered)//n,original_derivatives=checks,accepted=accepted)

for m in range(2,193,2):
    q=1<<m
    allowed=[k for k in range(m) if gcd((1<<k)+1,q-1)==1]
    assert allowed==list(range(0,m,m&-m))
for r in range(1,10):
    n=1<<r
    factors=[(1<<(1<<i))+1 for i in range(r)]
    assert prod(factors)==(1<<n)-1
    assert all(gcd(f,h)==1 for i,f in enumerate(factors) for h in factors[:i])
    assert all(pow(2,1<<i,f)==f-1 for i,f in enumerate(factors))
print(json.dumps(dict(small_towers=[finite(n,p) for n,p in [(2,7),(4,19),(8,285),(16,0x1100b)]],
    shift_tests_even_m_through=192,orbit_factorizations_through_degree=512,
    outer_degree_64_orbits=prod(p-1 for p in [3,5,17,257,65537]),
    allowed_80=list(range(0,40,8)),allowed_96=list(range(0,48,16))),indent=2))
