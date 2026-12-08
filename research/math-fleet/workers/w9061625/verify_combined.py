"""Verify minus and plus primality certificates without a primality-testing package.

For a plus certificate, a prime divisor d of N sees a unit of order N+1 in
the rank-two algebra over F_d. This requires N+1 <= d². Composite N has a
prime divisor d with d² <= N. The gcd check preserves each order condition
at every prime divisor of N. See quadratic-certificate.md.
"""
import argparse,gzip,hashlib,json
from math import gcd,prod
from pathlib import Path
from verify_pratt import partition_counts

def matmul(A,B,n):
    a,b,c,d=A;e,f,g,h=B
    return ((a*e+b*g)%n,(a*f+b*h)%n,(c*e+d*g)%n,(c*f+d*h)%n)

def matpow(A,k,n):
    out=(1,0,0,1)
    for bit in bin(k)[2:]:
        out=matmul(out,out,n)
        if bit=='1':out=matmul(out,A,n)
    return out

def check_factors(fs,target,known):
    assert fs and all(e>=1 and q in known for q,e in fs)
    assert [q for q,e in fs]==sorted(set(q for q,e in fs))
    assert prod(q**e for q,e in fs)==target

def verify(packet):
    C={2}
    for p,a,fs in packet['certificates']:
        assert p>2 and p not in C and 1<a<p
        check_factors(fs,p-1,C)
        assert pow(a,p-1,p)==1 and all(pow(a,(p-1)//q,p)!=1 for q,e in fs)
        C.add(p)
    for p,(D,a,b),fs in packet['plus']:
        assert p>2 and 0<=D<p and 0<=a<p and 0<=b<p
        check_factors(fs,p+1,C)
        A=(a,D*b%p,b,a)
        assert matpow(A,p+1,p)==(1,0,0,1)
        for q,e in fs:
            x,y,z,w=matpow(A,(p+1)//q,p)
            assert x==w and y==D*z%p
            assert gcd(p,gcd(x-1,z))==1
        C.add(p)
    plain,strict=partition_counts(1000);indices=set()
    for n,k,w in packet['witnesses']:
        assert 2<=n<=1000 and 1<=k<=n and n not in indices;indices.add(n)
        assert k*plain[n]*strict[n]*(plain[n]-strict[n])-1==w and w in C
    return dict(indices=len(indices),ordinary=len(packet['certificates']),quadratic=len(packet['plus']),
                missing=sorted(set(range(2,1001))-indices),
                maximum_bits=max(w.bit_length() for n,k,w in packet['witnesses']))

if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('packet',type=Path);ap.add_argument('--out',type=Path);a=ap.parse_args()
    blob=a.packet.read_bytes();result=verify(json.loads(gzip.decompress(blob)));result['sha256']=hashlib.sha256(blob).hexdigest()
    if a.out:a.out.write_text(json.dumps(result,indent=1)+'\n')
    print({k:(len(v) if k=='missing' else v) for k,v in result.items()})
