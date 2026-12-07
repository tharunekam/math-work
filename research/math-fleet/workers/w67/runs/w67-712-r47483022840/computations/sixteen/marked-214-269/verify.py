"""Replay the upper marked bounds from four pinned ordinary rosters."""
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import gzip
import json
import re
import subprocess
import sys
import tempfile

base=Path(__file__).resolve().parent
def read(path):
    raw=Path(path).read_bytes()
    return gzip.decompress(raw) if raw.startswith(b'\x1f\x8b') else raw
def stats(run):
    return {k:int(v) for k,v in re.findall(r'(\w+)=(\d+)',run.stderr.decode())}
def run(cmd,data=None):
    return subprocess.run([str(arg)for arg in cmd],input=data,capture_output=True,check=True)
def check(raw,digest):
    value=sha256(raw).hexdigest();assert value==digest;return value
high13, marked133, high11, small10, high14=map(read,sys.argv[1:])
digests={}
digests['E173_E174']=check(high13,'0867b7dc1d787861eb1c0d25a83e7e1add481a574d0d1c64d8b8bf95664760c8')
digests['marked_E133']=check(marked133,'2b34b1a767c177eecfca5ed404fc82c4d54c89f92a931613291a28df5819dd85')
digests['E100_E102']=check(high11,'96cd28cdb1fe2093422c3bd75f4f689fc7822d4f92a7177be09c5ed04d5bc2e8')
small=json.loads(small10)
ten=''.join(w+'\n'for e in [74,75]for w in small[f's10e{e}']).encode()
digests['E74_E75']=check(ten,'b64b3c079461ae74915c884dcf3d97e0e9c1273d563394f495514645e3a1ff79')
assert len(high14.splitlines())==286 and set(map(lambda w:w.count(b'1'),high14.splitlines()))=={220}
digests['E220']=sha256(high14).hexdigest()
output={'source_sha256':digests}
with tempfile.TemporaryDirectory()as temp:
    d=Path(temp)
    for label in ['regular-direct','flags','central14','central15']:
        run(['g++','-O3','-march=native','-std=c++20',base/(label+'.cpp'),'-o',d/label])
    run(['gcc','-O3','-march=native',base/'chain.c',base/'emit_flags.c','-o',d/'chain'])
    for lab,target,raw,node in [('central14',215,high13,17651205),('central15',270,high14,858858)]:
        obj=run([d/lab,target],raw);s=stats(obj)
        assert s['flags']==node and s['candidate_flags']==0 and obj.stdout==b''
        output[lab]=s
    def lift(n,e,src,label):
        obj=run([d/'chain',n,e,2**64-1,'/dev/stdin','-','-'],src)
        s=stats(obj);assert s['complete']==1
        output[label]=s
        return obj.stdout
    flags=run([d/'flags'],high11)
    assert stats(flags)['five_inside']==2489
    high132=lift(11,132,flags.stdout,'nonregular_E132')
    assert len(high132.splitlines())==443
    p133=[]
    triples=list(combinations(range(12),3))
    for w in marked133.decode().splitlines():
        edges={t for t,v in zip(triples,w,strict=True)if v=='1'}
        for c in range(12):
            if sum(c in t for t in edges)<33:continue
            for O in combinations([v for v in range(12)if v!=c],6):
                if any(tuple(sorted((c,a,b)))in edges for a,b in combinations(O,2)):continue
                p133.append(f"{w} {c} {sum(1<<v for v in O)} 1\n")
    assert len(p133)==1
    regular=run([d/'regular-direct'],ten)
    output['regular_E132']=stats(regular)
    for lab,parents in [('E133',''.join(p133).encode()),('nonregular',high132),('regular',regular.stdout)]:
        next13=lift(12,170,parents,'E170_from_'+lab)
        final=lift(13,215,next13,'E215_from_'+lab)
        assert not final
assert 8*169+5*168+172<11*215 and 7*131+5*130+132<10*170
assert 8*217+6*214+220==12*270
output['F14_8']=214;output['F15_8']=269
print(json.dumps(output,indent=2))
