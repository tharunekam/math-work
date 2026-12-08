"""Independent integer-only verifier of all count indices, bounds, factors and Lucas conditions."""
import argparse,gzip,json,hashlib
from math import prod
from pathlib import Path

def partition_counts(N):
    # Enumerate partitions by generating the two truncated products of series.
    ordinary=[1]+[0]*N;strict=ordinary.copy()
    for k in range(1,N+1):
        next_ordinary=ordinary.copy();next_strict=strict.copy()
        for n in range(k,N+1):
            next_ordinary[n]=ordinary[n]+next_ordinary[n-k]
            next_strict[n]=strict[n]+strict[n-k]
        ordinary,strict=next_ordinary,next_strict
    return ordinary,strict

def verify(packet):
    roots=packet['witnesses'];known={2};last=1
    for p,a,fs in packet['certificates']:
        assert p>last and p>2 and 1<a<p and fs
        assert all(e>=1 and q in known for q,e in fs)
        assert [q for q,e in fs]==sorted(set(q for q,e in fs))
        assert prod(q**e for q,e in fs)==p-1
        assert pow(a,p-1,p)==1 and all(pow(a,(p-1)//q,p)!=1 for q,e in fs)
        known.add(p);last=p
    p,q=partition_counts(1000);indices=set()
    for n,k,w in roots:
        assert 2<=n<=1000 and 1<=k<=n and n not in indices;indices.add(n)
        assert k*p[n]*q[n]*(p[n]-q[n])-1==w and w in known
    return {'certified_indices':len(indices),'smallest_missing':min(set(range(2,1001))-indices,default=None),
            'certificates':len(known)-1,'largest_prime_bits':max((r[2].bit_length() for r in roots),default=0)}
if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('packet',type=Path);a=ap.parse_args()
    data=a.packet.read_bytes();r=verify(json.loads(gzip.decompress(data)));r['packet_sha256']=hashlib.sha256(data).hexdigest()
    print(json.dumps(r,sort_keys=True))
