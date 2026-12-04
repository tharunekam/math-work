"""Replay the first full chunk of each segment and check a reproducible sample of its exact witness bytes."""
from hashlib import sha256
import json
from pathlib import Path
from random import Random
from struct import unpack_from
import subprocess,sys
from tempfile import TemporaryDirectory
from sympy import isprime
from verify_candidate import sums

family=sys.argv[1]
for tag in 'ABCD':
    full=Path(family+'-digest-'+tag+'.jsonl')
    items=[json.loads(l) for l in full.read_text().splitlines()]
    run=items[-1];chunk=next(d for d in items if 'chunk' in d)
    first,last=chunk['first_n'],chunk['last_n']
    step=run['modulus'];cap=run['clamp'];record=1+2*cap
    with TemporaryDirectory(dir='.') as td:
        dst=Path(td)/'witness.bin'
        run=subprocess.run(['./bulk_witness',str(first),str(last),str(run['residue']),str(step),'4000000',str(run['max_prime_sieve_rows']),str(cap),str(dst)],check=True,capture_output=True)
        stream=dst.read_bytes()
    digest=sha256(stream).hexdigest()
    assert digest==chunk['witness_sha256'] and len(stream)==chunk['witness_bytes']
    ref=sums(last);nrows=chunk['records'];rng=Random(154404+ord(tag))
    indices=sorted({0,nrows-1,*rng.sample(range(nrows),256)})
    packed=[]
    for k in indices:
        n=first+k*step
        b=stream[record*k:record*(k+1)];cnt=b[0]
        ii=unpack_from('<'+'H'*cap,b,1)
        assert len(set(ii[:cnt]))==cnt and list(ii[cnt:])==[65535]*(cap-cnt)
        for idx in ii[:cnt]:
            p=n-ref[idx]
            assert p>=3 and p%2 and isprime(p)
        true=min(cap,sum(isprime(n-x) for x in ref if x<=n-3))
        assert true==cnt
        packed.append(k.to_bytes(4,'little')+b)
    print(json.dumps({'part':tag,'first_chunk_witness_bytes':len(stream),'first_chunk_reproduced_sha256':digest,'independent_full_counts_and_each_prime_witness_checked':len(indices),'sample_seed':154404+ord(tag),'sample_index_and_record_sha256':sha256(b''.join(packed)).hexdigest()}),flush=True)
