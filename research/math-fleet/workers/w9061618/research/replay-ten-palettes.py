"""Restore both original streams and validate every ten-line palette decision."""
import argparse
import gzip
from hashlib import sha1, sha256
import json
from pathlib import Path
import shutil
import subprocess
import sys
from zipfile import ZipFile

parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('output',type=Path)
parser.add_argument('--regenerate-witnesses',action='store_true')
args=parser.parse_args()
here=Path(__file__).resolve().parent
out=args.output.resolve()
out.mkdir(parents=True,exist_ok=True)
def file_digest(path):
    with path.open('rb') as f:
        h=sha256()
        while block:=f.read(1048576):h.update(block)
    return h.hexdigest()
def unpack_gzip(source,dest):
    with gzip.open(source,'rb') as inp,dest.open('wb') as target:shutil.copyfileobj(inp,target)

with ZipFile(here.parent/'support-twelve-kernel-colorings/rank-ten/sources-and-complete-checker-receipts.zip') as archive:
    for member in ('models.txt','codes.txt'):
        data=('\n'.join(archive.read(member).decode().splitlines())+'\n').encode()
        (out/member).write_bytes(data)
expected=json.loads((here/'rank-10-enumeration.json').read_bytes())
manifest=json.loads((here/'streams/manifest.json').read_bytes())
for output,item in manifest.items():
    joined=out/output
    with joined.open('wb') as f:
        for part in item['parts']:
            raw=(here/'streams'/part['name']).read_bytes()
            assert len(raw)==part['size'] and sha256(raw).hexdigest()==part['sha256']
            assert sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()==part['git']
            f.write(raw)
    assert joined.stat().st_size==item['size'] and file_digest(joined)==item['sha256']
    name=output.removesuffix('.gz')
    unpack_gzip(joined,out/name)
    assert (out/name).stat().st_size==expected['files'][name]['size']
    assert file_digest(out/name)==expected['files'][name]['sha256']
tape=out/'palette-witnesses.bin'
unpack_gzip(here/'rank-10-palette-witnesses.bin.gz',tape)
identity=here/'rank-10-colors.json'
assert file_digest(out/'models.txt')==json.loads(identity.read_bytes())['bank_sha256']
assert file_digest(out/'codes.txt')=='40519919475c9aa9758f1e1d06896cc6b788e9182ee0e786c136436abfdb018d'
if args.regenerate_witnesses:
    regenerated=out/'regenerated.bin'
    subprocess.run(['node',str(here/'cover-census-colors.mjs'),str(out/'models.ndjson'),
                    str(out/'models.txt'),str(regenerated),'10'],check=True)
    assert file_digest(regenerated)==file_digest(tape)
subprocess.run([sys.executable,str(here/'verify-palette-stream.py'),str(out/'models.ndjson'),
                str(tape),str(out/'models.txt'),str(identity),str(out/'independent-colors.json')],check=True)
assert json.loads((out/'independent-colors.json').read_bytes())==json.loads((here/'independent-colors.json').read_bytes())
