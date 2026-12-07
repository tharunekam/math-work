"""Cold verification of the complete D(1297)=33 alternatives at native worlds 132 and 138.

Run this script from a W102 checkout; it locates all frozen source files relative to itself.
It creates only a temporary directory. Each invoked checker must complete successfully.
"""
import base64
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import zlib

here=Path(__file__).resolve().parent
P=here.parents[1]
deep=P.parents[0]
short=next(p for p in P.parents if p.name=='short-domain')
z=short.parent
read=lambda p:json.loads(p.read_bytes())
native=z/'template-bank/joint-independent/global-cap/unique-native-gluing/forest-native'
bank=native/'native-59984-physical.json'
absolute=native/'absolute-signed-638208.json'
catalog=short/'direction-33-native/fixed-host-quotient.json'
snapshot=deep/'unique-primary-1660-forbidden-cells-full.json'
direct=here/'verify-rare-third-domains.py'
q=read(here/'rare-worlds-132-138-third.json')


def run(script,*args):
    r=subprocess.run([sys.executable,str(script),*map(str,args)],check=True,stdout=subprocess.PIPE,text=True)
    return json.loads(r.stdout)


def add(a,b):
    return sum((a//3**i%3+b//3**i%3)%3*3**i for i in range(7))


def at(x):
    return min(x,add(x,x))


def main():
    with tempfile.TemporaryDirectory() as scratch:
        t=Path(scratch)
        cube=bytearray(zlib.decompress(base64.b64decode(read(snapshot)['zlib_base64'],validate=True)))
        assert hashlib.sha256(cube).hexdigest()=='c1e233cdc07e82f256bae02d5ad957a063631b0693a0a33d0cebfc3fa016decb'
        deltas=[read(P/'complete.json')['signed_inference']['representatives'],
                read(P/'third/first-26-complete.json')['additional_orbits'],
                read(P/'third/signed-after-26-638208.json')['further_absolute'],
                [r['remaining'] for r in read(P/'bare-forest/conditional-d33-18.json')['consequences']],
                [r['forbidden'] for r in read(P/'bare-forest/conditional-native-binaries.json')['new_orbits']]]
        for records in deltas:
            for d,total,*_ in records:
                for a in {d,at(add(d,total)),at(add(d,add(total,total)))}:
                    i=a*2187+total
                    cube[i//8]|=1<<(i%8)
        assert hashlib.sha256(cube).hexdigest()=='fe33ed14f054ff325132db4837e4a1768179d9a9b0c343353beaaf5f0a32448c'
        bits=t/'conditional.bin'
        bits.write_bytes(cube)
        direct_pairs=run(here/'verify-direct.py',short,bank)
        assert direct_pairs['checked']==1201 and direct_pairs['open_pairs']==718
        antecedents=run(here/'verify-compact-host-antecedents.py',here/'rare-four-physical.json',
                        here/'roster.json',bank,catalog,here)
        assert antecedents['physically_crossed_signed_native_choices']==10
        roots=run(here/'verify-rare-pairs.py',here/'rare-four-physical.json',short,catalog,absolute,bits)
        assert dict(roots['worlds'])[132]==['24:3125'] and dict(roots['worlds'])[138]==['24:557']
        initial=run(direct,here/'rare-worlds-132-138-third.json',here/'roster.json',catalog,bank,snapshot,short)
        assert initial[0]['remaining_ids']==[3189,3190] and initial[1]['remaining_ids']==[910,912,926,2578]
        r=read(here/'roster.json')
        tables={v['id']:v['cells'] for v in q['cases'][0]['candidate_tables']}
        r['native_tables']['13:3189']=tables[3189]
        wider=t/'roster.json'
        wider.write_text(json.dumps(r))
        last=run(direct,here/'world-132-last-83.json',wider,catalog,bank,snapshot,short)
        assert last[0]['complete_ids']==83 and not last[0]['remaining_ids']
        end=run(here/'verify-world-completions.py',here/'worlds-132-138-completions.json',
                short,catalog,absolute,bits,short/'direction-33-native/primary-1660-physical-delta.json',
                z/'nonvector-plane-1/conditional-39/native-host-check/marked-635162/bare-physical-class-4586-overlay.json',
                deep/'primary-1660-physical.json')
        assert dict(end['worlds'])=={132:['13:3189'],138:[]}
        print(json.dumps({'eliminated_worlds':[132,138],'direct_pairs':direct_pairs,'antecedents':antecedents,'prerequisite_worlds':roots,
                          'first_native_spaces':initial,'five_physical_leaves':end,'last_native_space':last},sort_keys=True))


if __name__=='__main__':main()
