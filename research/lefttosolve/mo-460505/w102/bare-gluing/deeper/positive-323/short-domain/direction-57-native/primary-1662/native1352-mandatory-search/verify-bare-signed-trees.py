"""Check signed line impossibilities from unconditional incidences on rooted specimen 323."""
import argparse
import base64
import hashlib
import json
from functools import lru_cache
from pathlib import Path
import struct
import zlib

N = 2187

@lru_cache(maxsize=48000)
def plus(x, y):
    digits = tuple(((x // (3 ** j)) + (y // (3 ** j))) % 3 for j in range(7))
    return sum(v * 3**i for i, v in enumerate(digits))

def lo(x):
    return min(x, plus(x,x))

def family(d,t):
    return min(lo(d),lo(plus(d,t)),lo(plus(d,plus(t,t))))*N+t

def check(tree_root, state, document):
    d = json.loads(document.read_bytes())
    if 'proof_zlib_base64' in d:
        raw = zlib.decompress(base64.b64decode(d['proof_zlib_base64'],validate=True))
        assert hashlib.sha256(raw).hexdigest() == d['proof_sha256']
        data = json.loads(raw)
        assert len(data)==d['proof_count']
    else:
        data = d['proofs']
    work=tree_root/'research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323'
    flags = bytearray()
    for i in [0,1150,2300,3450]:
        v = json.loads((work/'short-domain'/f'bare-physical-flags-{i}.json').read_bytes())
        b = zlib.decompress(base64.b64decode(v['flags_zlib_base64']))
        assert hashlib.sha256(b).hexdigest() == v['sha256']
        flags.extend(b)
    assert hashlib.sha256(flags).hexdigest() == 'ddfde96174fd844060fd17ecaf6ca6568b9792c161be92d8a304ef8cc99071c0'
    o = work/'nonvector-plane-1/conditional-39/native-host-check/marked-635162/bare-physical-class-4586-overlay.json'
    for i in json.loads(o.read_bytes())['new_exterior_indices']:
        assert flags[i] in (0,2)
        flags[i] = 2
    assert hashlib.sha256(flags).hexdigest() == '6118b3248ead3ff9804931b764cefa738409f2d417ba3339c8508da0816971ea'
    labels = (state/'classes.u32').read_bytes()
    assert hashlib.sha256(labels).hexdigest() == '00b88de0cbf2052a95c7a27a8dd6d6636ca6ba6aebcb23132cfa09f2e78a1981'
    source=(state/'bare.txt').read_bytes()
    assert hashlib.sha256(source).hexdigest() == '797a5b8dc1c18e8e1ac22ce166a7af2da9c6c9d0099c206edc2f0452c1c02635'
    bset={family(d,t) for d,t in (map(int,line.split()) for line in source.splitlines())}
    nsteps=ntr=0
    keys=set()
    for row in data:
        signed=tuple(sorted(row['keys']))
        assert signed not in keys and len(signed) in (1,2)
        keys.add(signed)
        known=set(); used=set()
        def has(x,t):
            return (x,t) in known or flags[x]==t
        for x,y,z,w,flag in row['steps']:
            assert min(x,y,z,w)>=0 and max(x,y,z,w)<len(flags)
            assert x//N==y//N==z//N and len({x,y,z})==3 and flag in (1,2)
            assert has(x,1) and has(y,flag)
            diff=plus(x%N,plus(y%N,y%N))
            total=plus(plus(x%N,y%N),z%N)
            k=family(diff,total)
            if k not in bset:
                assert k in signed
                used.add(k)
            assert struct.unpack_from('<I',labels,4*z)[0]==struct.unpack_from('<I',labels,4*w)[0]
            known.add((w,flag));nsteps+=1;ntr+=(w!=z)
        assert tuple(sorted(used))==signed
        terminal=[tuple(x) for x in row['terminal']]
        assert all(has(x,t) for x,t in terminal)
        if len(terminal)==2:
            assert terminal[0][0]==terminal[1][0] and {t for _,t in terminal}=={1,2}
        else:
            assert len(terminal)==len(set(terminal))==28 and all(t==1 for _,t in terminal)
            assert len({x//N for x,_ in terminal})==1
    return {'checked':len(keys),'coordinate_joins':nsteps,'nonidentity_class_transfers':ntr,'proof_file_sha256':hashlib.sha256(document.read_bytes()).hexdigest()}

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('checkout',type=Path);p.add_argument('data',type=Path);p.add_argument('proof',type=Path)
    args=p.parse_args();print(json.dumps(check(args.checkout,args.data,args.proof),sort_keys=True))
