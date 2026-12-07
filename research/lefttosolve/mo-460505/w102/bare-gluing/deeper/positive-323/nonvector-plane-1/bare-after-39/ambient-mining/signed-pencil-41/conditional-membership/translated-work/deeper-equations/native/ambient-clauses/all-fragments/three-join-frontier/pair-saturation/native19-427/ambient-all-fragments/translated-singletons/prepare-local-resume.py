"""Recover the exact previous exclusions for one locally reserved marked plane.

From this directory, run:
  python3 prepare-local-resume.py 5 earlier.json
  node translated-singletons.mjs combined 5 earlier.json proof.json
  python3 replay-translated-singletons.py proof.json
"""
import argparse
import base64
import hashlib
import json
from pathlib import Path
import zlib

HERE=Path(__file__).resolve().parent
N=2187
def read(f):return json.loads(f.read_bytes())
def add(a,b):
    return sum(((a//k+b//k)%3)*k for k in (1,3,9,27,81,243,729))
def rep(x):return min(x,add(x,x))
def digest(data):return hashlib.sha256(data).hexdigest()

def main(mark,out):
    assert 5<=mark<=64 and mark!=33
    prior=read(HERE/'absolute-654441.json')
    bits=bytearray(zlib.decompress(base64.b64decode(prior['bitmask_zlib_base64'],validate=True)))
    assert digest(bits)==prior['bitmask_sha256']=='536aec28be464bd77061cbf4e8fb31d0e8bc7eec85d62cbbe9bb8c0f46d210c5'
    keys=set(prior['new_keys']);assert len(keys)==436
    handled=[33,1,2,3,4]
    for f in range(5,mark):
        if f==33:continue
        q=read(HERE/'local'/f'mark-{f:04d}.json')
        assert q['start_sha256']==digest(bits) and q['mark']==f and q['previous_pair_anchors']==handled
        for name in ('one_sided_audit','two_sided_audit'):
            for h in q[name]['normalized_keys']:
                assert h not in keys;keys.add(h);d,s=divmod(h,N)
                axes={d,rep(add(d,s)),rep(add(d,add(s,s)))};assert d==min(axes)
                for a in axes:
                    j=a*N+s;assert not bits[j//8]&(1<<(j%8));bits[j//8]|=1<<(j%8)
        assert digest(bits)==q['global_final_sha256']
        handled.append(f)
    with out.open('x') as result:
        json.dump({'previous_global_keys':sorted(keys),'previous_pair_anchors':handled},result,separators=(',',':'))
        result.write('\n')
if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('mark',type=int);parser.add_argument('out',type=Path)
    a=parser.parse_args();main(a.mark,a.out)
