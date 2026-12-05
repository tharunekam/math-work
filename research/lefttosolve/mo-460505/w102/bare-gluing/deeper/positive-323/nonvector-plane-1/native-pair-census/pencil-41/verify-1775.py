"""Check three coplanar gluings and one signed noncollinearity directly in ternary coordinates."""
from base64 import b64decode
from hashlib import sha256
from pathlib import Path
import json
import runpy
import zlib

HERE=Path(__file__).resolve().parent
shared=runpy.run_path(str(HERE/'verify-fixed-vector-planes.py'))
native={shared['rep'](d):s for d,s in shared['verify_wide'].source_table(shared['ROOT']/'constructions',323).items()}
add,sub,rep=shared['add'],shared['sub'],shared['rep']
proof=json.loads((HERE/'rank-seven-1775.json').read_bytes())
prior=json.loads((HERE/'four-vector-planes.json').read_bytes())
pencil=next(r for r in prior['pencil_cases'] if r['t']==1775)
P=shared['force_pencil'](pencil,native)
assert len(P)==21 and P==set(proof['initial_21'])
matrix=json.loads((shared['STUDY']/'short-domain/nonvector-forbidden-sums.json').read_bytes())
mask=zlib.decompress(b64decode(matrix['bitmask_zlib_base64'],validate=True))
assert sha256(mask).hexdigest()==proof['nonlinear_evidence']['decoded_sha256']
fragments={}
for f in proof['native_fragments']:
    actual=shared['hull'](f['seed'],native)
    assert actual==set(f['native_hull'])
    fragments[f['id']]=actual
for kind,idx,shift,common,why,point in proof['actions']:
    H={add(x,shift) for x in fragments[idx]}
    assert kind=='glue-point' and point in H-P and set(common)<=P&H and len(set(common))==len(common)
    if why==['four']:
        assert len(common)==4
    else:
        x,y,z=common
        kind,d,t=why
        assert kind=='forbidden' and d in {rep(sub(x,y)),rep(sub(y,z)),rep(sub(x,z))} and t==add(x,add(y,z))
        key=2187*d+t
        assert mask[key//8] & (1<<(key%8))
    P.add(point)
assert len(P)==proof['forced_total']==28
print(json.dumps({'signed_sum':1775,'forced_points':len(P),'gluings':len(fragments),'initial':21}))
