"""Validate the exact dense formula against the sparse witness indices and odd cubes."""
from pathlib import Path
from hashlib import sha256
from math import isqrt
from time import monotonic
from datetime import datetime, timezone
import json

out = Path(__file__).resolve().parent
scout = out.parents[1] / 'next-scout-1032' / 'a185-feasibility'
prime_list = json.loads((scout/'dense-ps.json').read_text())
blocks = json.loads((out/'support.json').read_text())
width = 65536
limit = isqrt((max(prime_list)**3 - 1)//2)
trials = [d for d in range(2,limit+1) if all(d%k for k in range(2,isqrt(d)+1))]
periods = [(d,((1<<(d*((width+d-1)//d)))-1)//((1<<d)-1)) for d in trials]
started = monotonic(); results = []
for block in blocks:
    start = block['start']; cover = 0; operations = 0
    for p in prime_list:
        top = max(0,(p**3-1)//2-start)
        if top<2:
            continue
        killed = 0
        for d,period in periods:
            if d*d>top:
                break
            strike = period << (top%d)
            available = top-d*d+1
            if available<width:
                strike &= (1<<available)-1
            killed |= strike
            operations += 1
        valid = (1<<min(width,top-1))-1
        cover |= valid^(valid&killed)
    w = block['width']; valid = (1<<w)-1
    support = sum(1<<j for j in block['extra_offsets'])
    assert (cover|support)&valid == valid, start
    missing = valid^ (cover&valid)
    results.append(dict(start=start, width=w, strikes=operations, missing=missing.bit_count(),
                        missing_indices=[start+j for j in block['extra_offsets'] if (missing>>j)&1],
                        dense_mask_sha256=sha256(cover.to_bytes(width//8,'little')).hexdigest()))
receipt = dict(timestamp=datetime.now(timezone.utc).isoformat(),
               python_elapsed_seconds=round(monotonic()-started,2),
               domain_size=sum(b['width'] for b in blocks),
               uncovered_after_sparse_and_cubes=0,
               dense_missing=sum(r['missing'] for r in results),chunks=results)
(out/'dense-replay.json').write_text(json.dumps(receipt,separators=(',',':'))+'\n')
print(json.dumps({k:v for k,v in receipt.items() if k!='chunks'}))
