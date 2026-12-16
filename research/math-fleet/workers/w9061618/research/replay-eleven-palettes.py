"""Restore the complete final census layer and verify its original row orders and color decisions."""
import argparse
import gzip
from hashlib import sha1,sha256
import json
from pathlib import Path
import shutil
import subprocess
import sys
from zipfile import ZipFile

parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('previous_models',type=Path,help='models.ndjson from the ten-line replay')
parser.add_argument('output',type=Path)
parser.add_argument('--regenerate-witnesses',action='store_true')
args=parser.parse_args()
here=Path(__file__).resolve().parent
ten=here.parent/'ten-line-census'
out=args.output.resolve()
out.mkdir(exist_ok=True,parents=True)
def checksum(p):
    h=sha256()
    with p.open('rb') as f:
        while block:=f.read(1<<20):h.update(block)
    return h.hexdigest()
manifest=json.loads((here/'streams/manifest.json').read_bytes())
for name,item in manifest.items():
    archive=out/name
    with archive.open('wb') as dst:
        for part in item['parts']:
            data=(here/'streams'/part['name']).read_bytes()
            assert sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()==part['git']
            assert len(data)==part['bytes'] and sha256(data).hexdigest()==part['sha256']
            dst.write(data)
    assert archive.stat().st_size==item['bytes'] and checksum(archive)==item['sha256']
    if name!='edge-orders.bin.gz':
        with gzip.open(archive,'rb') as src,(out/name.removesuffix('.gz')).open('wb') as dst:
            shutil.copyfileobj(src,dst)
subprocess.run([sys.executable,str(here/'compact-extension-stream.py'),'check',str(args.previous_models),
                str(out/'edge-orders.bin.gz'),str(here/'enumeration.json')],check=True)
with ZipFile(here.parent/'support-twelve-kernel-colorings/rank-eleven/sources-and-complete-checker-receipts.zip') as bank:
    for name in ['models.txt','codes.txt']:
        txt=('\n'.join(bank.read(name).decode().splitlines())+'\n').encode()
        (out/name).write_bytes(txt)
assert checksum(out/'codes.txt')=='e1d79d76f6883bba826e164a5bd8fcbfb535aee605cce168a50995cd2df14e55'
if args.regenerate_witnesses:
    subprocess.run(['node',str(ten/'cover-census-colors.mjs'),str(out/'models.ndjson'),str(out/'models.txt'),
                    str(out/'regenerated.bin'),'11'],check=True)
    assert checksum(out/'regenerated.bin')==checksum(out/'palette-witnesses.bin')
subprocess.run([sys.executable,str(ten/'verify-palette-stream.py'),str(out/'models.ndjson'),
                str(out/'palette-witnesses.bin'),str(out/'models.txt'),str(here/'colors.json'),
                str(out/'independent-colors.json')],check=True)
assert json.loads((out/'independent-colors.json').read_bytes())==json.loads((here/'independent-colors.json').read_bytes())
