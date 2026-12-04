"""Verify each emitted witness, fixed-width little-endian record and per-chunk SHA-256."""
from collections import Counter
from hashlib import sha256
import json
from math import gcd
from pathlib import Path
from struct import unpack_from
import sys
from sympy import isprime
from verify_candidate import sums

def inspect(prefix):
    items=[json.loads(l) for l in Path(prefix+'.jsonl').read_text().splitlines()]
    run=items[-1]
    chunks=[r for r in items[:-1] if 'chunk' in r]
    payload=Path(prefix+'.stream').read_bytes()
    assert sha256(payload).hexdigest()==run['witness_stream_sha256']
    cap=run['clamp'];step=run['modulus'];rec=1+2*cap
    assert len(payload)==run['whole_progression_checked']*rec
    shifts=sums(run['hi'])
    n0=run['first_n'];ofs=0;hist=Counter();countmap={}
    for chunk in chunks:
        start=ofs;n=n0;lh=Counter()
        for _ in range(chunk['records']):
            c=payload[ofs]
            indices=unpack_from('<'+'H'*cap,payload,ofs+1)
            assert list(indices[c:])==[65535]*(cap-c) and len(set(indices[:c]))==c
            for i in indices[:c]:
                assert i<len(shifts) and n-shifts[i]>2 and (n-shifts[i])%2 and isprime(n-shifts[i])
            true=min(cap,sum(isprime(n-x) for x in shifts if x<=n-3))
            assert true==c
            countmap[n]=true
            lh[c]+=1;hist[c]+=1;n+=step;ofs+=rec
        assert n0==chunk['first_n'] and n-step==chunk['last_n']
        assert ofs-start==chunk['witness_bytes']
        assert sha256(payload[start:ofs]).hexdigest()==chunk['witness_sha256']
        assert list(lh[i] for i in range(cap+1))==chunk['histogram']
        n0=n
    assert list(hist[i] for i in range(cap+1))==run['histogram_clamped']
    return {'file':prefix,'all_witnesses_and_counts_verified':True,'n':len(countmap),'chunks':len(chunks),'sha256':sha256(payload).hexdigest(),'clipped_three_anchors':{n:c for n,c in countmap.items() if n in (166783506456973,923076444540835)},'newly_eligible_shifts':len(sums(run['last_n']))-len(sums(run['first_n'])),'sieve_already_reached_cap':len(countmap)-run['exact_full_fallback_count'],'stride_prime_equalities_in_legal_residuals':sum(any(n-x>2 and step%(n-x)==0 and isprime(n-x) for x in shifts if x<=n-3) for n in countmap)}

print(json.dumps([inspect(s) for s in sys.argv[1:]],indent=2))
