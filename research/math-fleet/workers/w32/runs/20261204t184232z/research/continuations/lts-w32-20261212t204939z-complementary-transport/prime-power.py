"""Exact translated reciprocal-circle masks, including prime-power denominator erasure."""
from fractions import Fraction as F
import json,math,itertools
from transport import add,sub,mul,conj,N,scale,prod,gaussian

def power(z,e):return prod([z]*e)
def make_z(factors,h):
    g=prod(power(gaussian(p),e) for p,e in factors);q=N(g)
    w=scale(mul(g,g),h)
    assert math.gcd(q,math.gcd(*w))==1 and N(w)==q*q*h*h
    return (F(w[0],q),F(w[1],q)),q

def experiment(classes,H,d,valid=True):
    W=[(*make_z(fs,h),h) for fs in classes for h in H if math.gcd(h,math.prod(p**e for p,e in fs))==1]
    A={(F(0),F(0))}|{sub(scale(z,-1),d) for z,q,h in W}
    B={add(a,d) for a in A}; assert not A&B and len(A)==len(B)
    L={N(sub(a,b)) for a in A for b in B}; assert 0 not in L
    rev=set(); cert=[]
    for z,q,h in W:
        l=N(add(z,scale(d,2))); assert N(z)==h*h and h*h in L and l in L
        if valid: assert math.gcd(N(d),q)==1 and l.denominator==q
        rev.add(l);cert.append([q,h,l.denominator])
    assert len(A)==len(W)+1
    return dict(classes=classes,d=d,H=H,n=len(A),palette=len(L),witnesses=len(W),reverseLabels=len(rev),denominatorClasses=len({x.denominator for x in L}),certificates=cert,edges=len(A)**2)

if __name__=='__main__':
    classes=[[(13,1)],[(13,2)],[(13,3)],[(17,3)],[(101,2)],[(109,3)],[(1009,2)],[(13,2),(17,3)],[(13,3),(101,2)],[(109,2),(1009,2)]]
    rows=[]
    for d in [(1,0),(1,2),(2,3),(4,1),(5,2),(6,1)]:
        if any(math.gcd(N(d),p)!=1 for fs in classes for p,e in fs):continue
        for hmax in [9,31,61]:rows.append(experiment(classes,list(range(1,hmax+1,2)),d))
    # Nonisotropic hypothesis is necessary: d=(2,3) has norm 13, same orientation as the numerator.
    sharp=experiment([[(13,e)] for e in range(1,7)],[1,3,5,7],(2,3),False)
    assert all(den==q//13 for q,h,den in sharp['certificates'])
    for r in rows+[sharp]:print({k:v for k,v in r.items() if k not in ['certificates','classes','H']})
    with open('prime-power-results.json','w') as f:json.dump(dict(valid=rows,sharp=sharp,totalEdges=sum(r['edges'] for r in rows+[sharp])),f,indent=2)
