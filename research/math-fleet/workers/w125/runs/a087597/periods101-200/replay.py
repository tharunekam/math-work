"""Replay exact factorizations, prime proofs and the registered H2 endpoint test."""
from math import gcd, prod
from pathlib import Path
import json


def check_small(certificates):
    checked = {2}
    for n in sorted(map(int,certificates)):
        if n == 2:
            continue
        node = certificates[str(n)]
        factors = {int(p):int(e) for p,e in node['minus_one'].items()}
        assert factors and factors.keys() <= checked and all(e>0 for e in factors.values())
        assert prod(p**e for p,e in factors.items()) == n-1
        for p in factors:
            a = node['witnesses'][str(p)]
            assert pow(a,n-1,n)==1 and gcd(pow(a,(n-1)//p,n)-1,n)==1
        checked.add(n)
    return checked


def add(p,q,a,n):
    if p is None:
        return q
    if q is None:
        return p
    x,y=p
    u,v=q
    if x==u:
        if (y+v)%n==0:
            return None
        assert y==v
        numerator,denominator=3*x*x+a,2*y
    else:
        numerator,denominator=v-y,u-x
    # An inverse can only be used when the denominator is a unit modulo n.
    slope=numerator*pow(denominator,-1,n)%n
    xx=(slope*slope-x-u)%n
    return xx,(slope*(x-xx)-y)%n


def multiply(k,p,a,n):
    result=None
    while k:
        if k%2:
            result=add(result,p,a,n)
        k//=2
        if k:
            p=add(p,p,a,n)
    return result


def check_elliptic(n,chain,small):
    expected=n
    for N,t,s,a,point in chain:
        assert N==expected and N>2 and N%2 and t*t<4*N
        m=N+1-t
        assert s>0 and m%s==0
        q=m//s
        # Exact integer equivalent of q > (N^(1/4)+1)^2.
        r=q-1
        assert r>0 and r*r>N and (r*r+N)**2 > (2*r+4)**2*N
        x,y=(v%N for v in point)
        b=(y*y-x*x*x-a*x)%N
        assert gcd(4*a**3+27*b*b,N)==1
        R=multiply(s,(x,y),a,N)
        assert R is not None
        assert multiply(q,R,a,N) is None
        expected=q
    assert chain and expected in small


def endpoints(width,factors):
    Q=10**width-1
    v=prod(p**(e//2) for p,e in factors.items())
    M=v*v
    checked=0
    survivors=[]
    for c in (2,5):
        residues={c*a*a%M for a in range(M)}
        for r in sorted(residues|{M}):
            checked+=1
            digits=str(r*(Q//M)).zfill(width)
            assert len(digits)==width
            e=0
            previous=int(digits[-1])
            for letter in digits:
                digit=int(letter)
                e=10*e+abs(digit-previous)
                previous=digit
            if M*e%Q or (M*e//Q)%M not in residues:
                continue
            if len(set(digits))>1:
                survivors.append([c,r,e])
    return {'width':width,'v':v,'tested':checked,'nonconstant':survivors}


def main():
    here=Path(__file__).resolve().parent
    data=json.loads((here/'certificates.json').read_text())
    small=check_small(data['lucas'])
    proved=set(small)
    for ns,chain in data['ecpp'].items():
        n=int(ns)
        check_elliptic(n,chain,small)
        proved.add(n)
    rows=[]
    for wstr,row in sorted(data['factors'].items(),key=lambda x:int(x[0])):
        w=int(wstr)
        f={int(p):int(e) for p,e in row.items()}
        assert f.keys()<=proved and all(e>0 for e in f.values())
        assert prod(p**e for p,e in f.items())==10**w-1
        rows.append(endpoints(w,f))
    result={'small_primes_verified':len(small),'elliptic_prime_proofs':len(data['ecpp']),
            'widths':len(rows),'first':rows[0]['width'],'last':rows[-1]['width'],
            'candidate_rows':sum(r['tested'] for r in rows),'max_v':max(r['v'] for r in rows),
            'nonconstant_survivors':sum(len(r['nonconstant']) for r in rows),'rows':rows}
    print(json.dumps(result,indent=2,sort_keys=True))


if __name__=='__main__':
    main()
