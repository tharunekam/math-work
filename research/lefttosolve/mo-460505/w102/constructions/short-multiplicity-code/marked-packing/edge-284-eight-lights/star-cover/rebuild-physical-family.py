"""Read the original core-graph git blobs or an existing local directory of them."""
import argparse
import hashlib
import io
import json
from pathlib import Path
import urllib.request

PIN='91dfc6564889b840f837d868d822af12f8b231c5'
ROOT='research/lefttosolve/mo-460505/w102/constructions/short-multiplicity-code/marked-packing/nonabelian/all-order-32/edge-284-multiple-negatives/eight-lights/core-graphs'
parser=argparse.ArgumentParser()
parser.add_argument('--directory',type=Path,help='existing checkout of core-graphs')
parser.add_argument('output',type=Path)
args=parser.parse_args()
manifest=json.loads(Path(__file__).with_name('original-core-git-blobs.json').read_bytes())
def get(name):
    if args.directory:
        data=(args.directory/name).read_bytes()
    else:
        url=f'https://raw.githubusercontent.com/tharunekam/math-work/{PIN}/{ROOT}/{name}'
        with urllib.request.urlopen(url,timeout=60) as response:data=response.read()
    git_blob=hashlib.sha1(b'blob '+str(len(data)).encode()+b'\x00'+data).hexdigest()
    assert git_blob==manifest[name],name
    return json.loads(data)
result=io.StringIO()
for i,item in enumerate(get('index.json')['groups']):
    record=get(item['file']);fixed=record['known_signed'];blocks=record['complete_double_blocks']
    extras=sorted(set().union(*map(set,blocks))-set(fixed));assert len(extras)==3
    print(i,len(record['candidate_rays']),*fixed,*extras,file=result)
    for block in blocks:print(*block,file=result)
    print(*record['candidate_rays'],file=result)
raw=result.getvalue().encode('ascii')
assert hashlib.sha256(raw).hexdigest()=='039a1372d66139256c0df97795eedad21c68189f4ad68f07ef0bf2f5de8685f6'
args.output.write_bytes(raw)
print('22 original physical inputs and exact 43,180-byte encoding verified')
