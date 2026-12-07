"""Replay divisor inversion, simultaneous saturation and the shifted-row obstruction."""

from itertools import combinations_with_replacement

def spectrum(D,H):
    return [sum(x%d==0 for x in D) for d in range(1,H+1)]

def inverse(v):
    H=len(v)
    b=[0]*(H+1)
    for d in range(H,0,-1):
        b[d]=v[d-1]-sum(b[d+d::d])
    return {d for d in range(1,H+1) if b[d]==1} if all(x in (0,1) for x in b) else None

def prime(n):
    return n>=2 and all(n%k for k in range(2,int(n**.5)+1))

def shifted_row(H):
    k=H//2
    p=3*(H+2)+1
    while not prime(p):
        p+=1
    B=4*p
    M=3*(4*(B+1)*p+1)+1
    S=[y for d in range(k,H) for y in (-d,d)]+[H+2]
    def site(y):
        t=M*(H+y)
        return (t+4*(pow(y,4,p)+B*pow(y,2,p))+t%2)//2
    A=sorted(map(site,S))
    assert (A[-1]-A[0])//M==H
    triples=[sum(t) for t in combinations_with_replacement(A,3)]
    assert len(triples)==len(set(triples))
    for d in range(1,H+1):
        residues=[a%(d*M) for a in A]
        v=sum(residues.count(r)>1 for r in residues)
        U=2*((H//d+1)//2)
        assert v==(U if d<H else U-2)
    return len(triples)

if __name__=='__main__':
    count=0
    for H in range(1,19):
        J=set(range(H//2+1,H+1))
        endpoint=[(H//d+1)//2 for d in range(1,H+1)]
        assert spectrum(J,H)==endpoint
        for mask in range(1<<H):
            D={i+1 for i in range(H) if mask>>i&1}
            if any(a+b in D for a in D for b in D):
                continue
            v=spectrum(D,H)
            assert inverse(v)==D
            assert all(x<=y for x,y in zip(v,endpoint))
            assert (v==endpoint)==(D==J)
            if H>=10 and v[0]==endpoint[0]:
                allowed=[J,set(range(1,H+1,2))]
                if H%2==0:
                    allowed.append(set(range(H//2,H)))
                assert D in allowed
            count+=1
    print('all finite sum-free divisor profiles:',count)
    for H in (2,4,8,16,32,64):
        print('exact same-width last-divisor obstruction:',H,shifted_row(H))
