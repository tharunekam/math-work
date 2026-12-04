"""Regenerate every q3443 upper overhang and run the constrained lower transfers."""
from argparse import ArgumentParser
from hashlib import sha256
import json
from pathlib import Path
import struct
import subprocess
import time
import zlib


def main(quad_zlib, frozen, out):
    here=Path(__file__).resolve().parent
    words=zlib.decompress(quad_zlib.read_bytes())
    assert sha256(words).hexdigest()=='15a5729664a34ba37f9760db1a0ce01fbaf947bd1e22a1295c376d1db102cd03'
    quads=[list(v) for v in struct.iter_unpack('BBBB',words)]
    data=frozen.read_bytes()
    assert sha256(data).hexdigest()=='cdbf623e1a51a443b6cd7748872453d7c71ce8bd5762ee70a074bbee445ca845'
    triples=[[16*(v//64)+v%64 for v in p] for p in json.loads(data) if len(p)==3 and all(v//64<16 and v%64<16 for v in p)]
    assert len(quads)==29451 and len(triples)==554
    out.mkdir(parents=True,exist_ok=False)
    for name in ['port-labels','check-lower']:
        subprocess.run(['g++','-std=c++20','-O3',str(here/(name+'.cpp')),'-o',str(out/name)],check=True)
    inp='554 29451\n'+'\n'.join(' '.join(map(str,p)) for p in triples+quads)+'\n'
    start=time.monotonic()
    labels=subprocess.run([str(out/'port-labels')],cwd=out,input=inp,capture_output=True,text=True,check=True)
    lower=subprocess.run([str(out/'check-lower')],cwd=out,capture_output=True,text=True,check=True)
    expected={'coverage.tsv':'4009cf9bddf071477632b6167b72ccbfc5cf1a4c9c2bb54027194faea927d4cd',
              'terminal.tsv':'4ea1ef242c27a7d272af33bba37e845fbf5d9aa5833eaa9aaeb8a20817ee740f'}
    for name,digest in expected.items():
        assert sha256((out/name).read_bytes()).hexdigest()==digest
    assert len((out/'conflicts.tsv').read_text().splitlines())==40
    print(labels.stderr+lower.stdout+lower.stderr)
    print('elapsed_seconds',round(time.monotonic()-start,2))


if __name__=='__main__':
    p=ArgumentParser()
    for key in ['quad_zlib','frozen','out']:p.add_argument(key,type=Path)
    a=p.parse_args()
    main(a.quad_zlib,a.frozen,a.out.resolve())
