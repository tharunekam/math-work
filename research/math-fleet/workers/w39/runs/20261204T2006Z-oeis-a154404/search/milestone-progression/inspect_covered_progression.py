"""Exact bounded inspection of a CRT progression covering all selected anchors.

A witness payload records an actual odd prime shift for each enumerated integer and
can be checked separately without trusting the covering solver. Counts refer to
distinct shifts, sufficient for deciding existence of a representation.
"""
import argparse
from collections import Counter
import json
from pathlib import Path
from struct import pack, unpack
from hashlib import sha256
from sympy import isprime
from verify_candidate import sums, LIMIT

def run(packet,lo,hi,witness_file,verify):
    assert 5<=lo<=hi<=LIMIT
    mod,res=packet['modulus'],packet['residue']
    ps=dict(packet['prime_residues'])
    assert all(isprime(p) and res%p==r for p,r in ps.items())
    from math import prod
    assert mod==prod(ps)
    seq=range(lo+(res-lo)%mod,hi+1,mod)
    shifts=sums(hi)
    assert len(shifts)<65535
    if verify:
        data=witness_file.read_bytes()
        assert len(data)==2*len(seq)
        for n,(k,) in zip(seq,(unpack('<H',data[j:j+2]) for j in range(0,len(data),2))):
            assert k<len(shifts)
            p=n-shifts[k]
            assert p>2 and p%2 and isprime(p)
        return {'verified_direct_witnesses':len(seq),'witnesses_sha256':sha256(data).hexdigest()}
    active=[(i,x) for i,x in enumerate(shifts) if all(x%p!=r for p,r in ps.items())]
    indices={x:i for i,x in enumerate(shifts)}
    primes=sorted(p for p in ps if p>2)
    hist=Counter()
    best=None
    best_n=[]
    data=bytearray()
    for n in seq:
        # Some small odd primes may equal the wheel divisor itself. Include
        # their offsets separately, even though the ordinary mask excluded them.
        candidates=[i for p in primes if n-p in indices for i in [indices[n-p]]]
        for i,x in active:
            z=n-x
            if z<3:break
            if z%2 and isprime(z):candidates.append(i)
        if len(candidates)!=len(set(candidates)):raise ValueError('overlapping wheel exception')
        count=len(candidates)
        hist[count]+=1
        if best is None or count<best:
            best,best_n=count,[n]
        elif count==best:best_n.append(n)
        data.extend(pack('<H',min(candidates, default=65535)))
    witness_file.write_bytes(data)
    return {'lo':lo,'hi':hi,'modulus':mod,'residue':res,'progression_count':len(seq),
            'minimum_distinct_prime_shifts':best, 'minimizers':best_n,
            'histogram':dict(sorted(hist.items())),'witnesses_sha256':sha256(data).hexdigest()}

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('packet',type=Path)
    p.add_argument('lo',type=int)
    p.add_argument('hi',type=int)
    p.add_argument('witness_file',type=Path)
    p.add_argument('--verify',action='store_true')
    args=p.parse_args()
    print(json.dumps(run(json.loads(args.packet.read_text()),args.lo,args.hi,args.witness_file,args.verify)))
