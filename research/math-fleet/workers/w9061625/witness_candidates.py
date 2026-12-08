"""Compute both partition tables two independent ways and enumerate candidate k."""
import argparse
import gzip
import hashlib
import json
from pathlib import Path
from sympy import isprime

def counts(N):
    ordinary=[1]+[0]*N
    strict=ordinary.copy()
    for i in range(1,N+1):
        for n in range(i,N+1):
            ordinary[n]+=ordinary[n-i]
        for n in range(N,i-1,-1):
            strict[n]+=strict[n-i]
    pent=[]
    i=1
    while i*(3*i-1)//2<=N:
        sign=1 if i%2 else -1
        pent.extend([(i*(3*i-1)//2,sign),(i*(3*i+1)//2,sign)])
        i+=1
    euler=[1]
    for n in range(1,N+1):
        euler.append(sum(sign*euler[n-d] for d,sign in pent if d<=n))
    distinct=[euler[n]-sum(sign*euler[n-2*d] for d,sign in pent if 2*d<=n) for n in range(N+1)]
    assert euler==ordinary and distinct==strict
    return ordinary,strict

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--max',type=int,default=1000)
    ap.add_argument('--output',type=Path,required=True)
    opt=ap.parse_args();p,q=counts(opt.max)
    rows=[]
    for n in range(2,opt.max+1):
        M=p[n]*q[n]*(p[n]-q[n])
        ks=[k for k in range(1,n+1) if isprime(k*M-1)]
        assert ks, n
        rows.append([n,p[n],q[n],ks])
    data=dict(description="Candidates only until each prime has an independently checked certificate.",
              target="oeis-a239207.R1.H1",ordinary_and_distinct="Coin change and independent Euler recurrences agree.",
              probable_prime_filter="SymPy isprime; numbers beyond the deterministic range require certificates.",rows=rows)
    raw=json.dumps(data,separators=(',',':')).encode()+b'\n'
    opt.output.write_bytes(gzip.compress(raw,mtime=0))
    assert gzip.decompress(opt.output.read_bytes())==raw
    print('n',len(rows),'passed',sum(len(v[3]) for v in rows),'maximum alternatives',max(len(v[3]) for v in rows),
          'largest bit length',max((v[3][-1]*v[1]*v[2]*(v[1]-v[2])-1).bit_length() for v in rows),
          'sha256',hashlib.sha256(opt.output.read_bytes()).hexdigest())
if __name__=='__main__':main()
