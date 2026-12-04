"""Rebuild the four-hole clear-axis corner catalogue and q3443 top-hole pair list."""
from argparse import ArgumentParser
import base64
from hashlib import sha256
import json
from pathlib import Path
import struct
import subprocess
import zlib


def run(old_path, lifted_path, triple_path, out):
    src=Path(__file__).resolve().parent
    masks=[]
    for path,expected in [(old_path,'2c51d0e8e1e1ccf37f7f2bbb55428671bbbb6518d001606cba26e68a20a4c662'),
                          (lifted_path,'af1226c72798a25c1c290dc8e3d5280815309bfe9bedc0604721e649225d0754')]:
        raw=path.read_bytes();assert sha256(raw).hexdigest()==expected
        masks.extend(json.loads(raw))
    entries=[0]*256
    for j,m in enumerate(masks):
        for r,c in m:entries[16*r+c]|=1<<j
    frozen=triple_path.read_bytes()
    assert sha256(frozen).hexdigest()=='cdbf623e1a51a443b6cd7748872453d7c71ce8bd5762ee70a074bbee445ca845'
    triples=[[16*(v//64)+v%64 for v in e] for e in json.loads(frozen)
             if len(e)==3 and all(v//64<16 and v%64<16 for v in e)]
    assert len(triples)==554
    out.mkdir(parents=True,exist_ok=False)
    for f in ('four-corner','pair-top'):
        subprocess.run(['g++','-std=c++20','-O3',str(src/(f+'.cpp')),'-o',str(out/f)],check=True)
    p=subprocess.run([str(out/'four-corner')],input=' '.join(map(str,entries)),capture_output=True,text=True,check=True)
    layers,table=p.stdout.split('TABLE ')
    words=[int(x) for x in table.strip().split(',') if x]
    raw=b''.join(struct.pack('<I',x) for x in words)
    assert len(words)==29451 and sha256(raw).hexdigest()=='15a5729664a34ba37f9760db1a0ce01fbaf947bd1e22a1295c376d1db102cd03'
    (out/'four-local-u32le.zlib').write_bytes(zlib.compress(raw,9))
    quads=[[(x>>(8*i))&255 for i in range(4)] for x in words]
    rows=[f'{len(triples)} {len(quads)}']+[' '.join(map(str,p)) for p in triples+quads]
    q=subprocess.run([str(out/'pair-top')],input='\n'.join(rows)+'\n',text=True,capture_output=True,check=True)
    output=q.stdout.encode()
    assert len(output.splitlines())==21277 and sha256(output).hexdigest()=='5dbcad03aa7e29bc7242eb507d48df40e943308047ca051fe5a9635d4eb0914a'
    assert output==zlib.decompress(base64.b64decode((src/'top-pairs.tsv.zlib.b64').read_bytes()))
    (out/'pairs.tsv').write_bytes(output)
    print(layers+q.stderr)


if __name__=='__main__':
    p=ArgumentParser()
    for k in ['old','lifted','triples','out']:p.add_argument(k,type=Path)
    a=p.parse_args()
    run(a.old,a.lifted,a.triples,a.out.resolve())
