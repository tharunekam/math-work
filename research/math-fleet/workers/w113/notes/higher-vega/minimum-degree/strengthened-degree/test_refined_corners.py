"""Check that changes to an authenticated menu cannot pass as the same witness."""
import base64
from copy import deepcopy
import json
import lzma
from pathlib import Path
from verify_refined_corners import verify
here=Path(__file__).resolve().parent
rows=json.loads(lzma.decompress(base64.b64decode((here/'point-corners.json.xz.b64').read_bytes())))['cases']
c=rows[0]
def probability(q): q['mixture'][0][0]+=1
def corner(q): q['source_corners'][1]=q['source_corners'][0]
def order(q): q['group_orders'][0][1]=q['group_orders'][0][0]
def selector(q):
    spec=next(s for opt in q['corner_options'] for k,s in opt if k=='p')
    spec[0][1]+=1
def allocation(q): q['mixture'][0][1][0]=len(q['corner_options'][0])
def alias(q):
    choose=next(opts for opts in q['corner_options'] if any(k=='p' for k,s in opts))
    spec=next(s for k,s in choose if k=='p');spec.append(spec[0])
tests=(probability,corner,order,selector,allocation,alias)
for f in tests:
    q=deepcopy(c);f(q)
    try:verify(q)
    except AssertionError:pass
    else:raise ValueError(f.__name__+' was accepted')
print(json.dumps({'genuine':verify(c),'rejected':[f.__name__ for f in tests]},indent=2,sort_keys=True))
