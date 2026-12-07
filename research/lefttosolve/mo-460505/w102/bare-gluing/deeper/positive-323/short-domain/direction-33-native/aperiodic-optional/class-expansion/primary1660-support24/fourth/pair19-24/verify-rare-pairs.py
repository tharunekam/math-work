"""Independently verify compact translated-plane conflicts for selected native pairs.

USAGE: python3 verify-rare-pairs.py CASES.json bare_flags_dir fixed-host-quotient.json absolute_mask.json conditional_mask.bin
The conditional bitmap is raw LSB-first. Its SHA-256 must equal the signed projection for all 15,577 native binaries.
"""
import base64
import hashlib
import itertools
import json
import runpy
import sys
import zlib
from pathlib import Path

here=Path(__file__).resolve().parent
helper=here/'verify-first-59.py'
if not helper.exists(): helper=here.parent/'verify-first-59.py'
G=runpy.run_path(str(helper))
load, add, axis, canonical, opp = [G[k] for k in ('load','add','axis','canonical','opp')]


def main():
    obj = load(sys.argv[1])
    flags = bytearray(3481*2187)
    for k in (0,1150,2300,3450):
        p=load(Path(sys.argv[2])/f'bare-physical-flags-{k}.json')
        block=zlib.decompress(base64.b64decode(p['flags_zlib_base64'],validate=True))
        flags[k*2187:k*2187+len(block)] = block
    assert hashlib.sha256(flags).hexdigest()=='ddfde96174fd844060fd17ecaf6ca6568b9792c161be92d8a304ef8cc99071c0'
    bare = G['bare_table'](load(sys.argv[3])['catalogue'])
    abs_file=load(sys.argv[4])
    absolute=zlib.decompress(base64.b64decode(abs_file['bitmask_zlib_base64'],validate=True))
    assert hashlib.sha256(absolute).hexdigest()=='0f6e4906d2b0864c35d95f556b7b3e3f78f98ac56cde728d8d2d8940d532dc70'
    conditional=Path(sys.argv[5]).read_bytes()
    assert hashlib.sha256(conditional).hexdigest()=='fe33ed14f054ff325132db4837e4a1768179d9a9b0c343353beaaf5f0a32448c'
    total=0; inside=0; exterior=0; classes={}
    for world in obj['worlds']:
        geom=world['geometry']
        survivors=[]
        for r in geom['results']:
            if r['intersection']['status']!='excluded':
                survivors.append(r['keys'][1])
        assert survivors==geom['open']
        canonical_keys = {tuple(r['keys']) for r in geom['results'] if r['intersection']['status']=='excluded'}
        assert canonical_keys=={tuple(c['keys']) for c in world['compact']}
        for c in world['compact']:
            assert c['flag_source']=='bare'
            signed=dict(bare)
            for d,t in c['extra']:
                assert d*2187+t==canonical(d,t)
                for a in (d,axis(d,t),axis(d,opp[t])):
                    assert signed.setdefault(a,t)==t
            known=set()
            for row in c['membership']:
                f=row['fragment']
                for kind,*q in row['trace']:
                    if kind=='base':
                        ff,x,s=q
                        assert f==ff and flags[2187*f+x]==s and s in (1,2)
                    else:
                        x,y,d,t,z=q
                        sign={'inside':1,'outside':2}[kind]
                        assert (f,x,1) in known and (f,y,sign) in known
                        assert len({x,y,z})==3 and axis(x,y)==d and signed[d]==t==add(x,add(y,z))
                        x,s=z,sign
                        if s==1: inside+=1
                        else: exterior+=1
                    known.add((f,x,s))
                assert all((f,x,s) in known for x,s in row['targets'])
            kind,a,b,h,side,u,common,*extra=c['rule']
            assert len(set(common))==len(common)>=3
            assert all((a,x,1) in known and (b,add(x,h),1) in known for x in common)
            if side==0:
                assert (a,u,1) in known and (b,add(u,h),2) in known
            else:
                assert side==1 and (b,u,1) in known and (a,add(u,opp[h]),2) in known
            if kind=='cross_four':
                assert len(common)>=4
            else:
                assert len(common)==3
                d,t=extra[:2]
                assert t == add(common[0],add(common[1],common[2]))
                assert d in [axis(x,y) for x,y in itertools.combinations(common,2)]
                if kind=='cross_physical':
                    f,x,y,z=extra[2:]
                    assert axis(x,y)==d and x!=y and add(x,add(y,z))==t
                    assert (f,x,1) in known and (f,y,1) in known and (f,z,2) in known
                else:
                    assert kind=='cross_negative'
                    signed_mask={'absolute638208':absolute,'conditional1575739':conditional}[c['signed_negative']['mask']]
                    i=2187*d+t
                    assert (signed_mask[i//8] >> (i%8)) & 1
            total+=1
            classes[kind]=classes.get(kind,0)+1
    print(json.dumps({'verified_leaves':total,'terminals':classes,'inside_joins':inside,
                      'exterior_joins':exterior,'worlds':[(x['world'],x['geometry']['open']) for x in obj['worlds']]},
                     sort_keys=True))


if __name__=='__main__':
    main()
