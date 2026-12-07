"""Restore the exact native-domain bitmap and signed negative cube for the 7#1352 projection."""
import argparse,base64,hashlib,json,zlib
from pathlib import Path
from urllib.request import urlopen
def sha(x):return hashlib.sha256(x).hexdigest()
p=argparse.ArgumentParser(description=__doc__);p.add_argument('checkout',type=Path);p.add_argument('output',type=Path);args=p.parse_args()
z='research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/'
f=z+'template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/'
def read(commit,path):
    local=args.checkout/path
    if local.is_file():return json.loads(local.read_bytes())
    return json.load(urlopen('https://raw.githubusercontent.com/tharunekam/math-work/'+commit+'/'+path,timeout=60))
rows=read('25abd8ada7675dfb2a5eaaa7f30c52e95ba5efca',f+'root-861356/native-domain-7751.json')
j=next(s for s in rows['native_domains'] if s['id_at_7']==1352)
b=base64.b64decode(j['raw_native_36x8192_LSB_base64'])
assert sha(b)=='f22d3c5c3fe7215552c637a60a843391e68ece893dd71835346b8339ac349fa1'
args.output.mkdir(parents=True,exist_ok=True)
(args.output/'authorized.tsv').write_text(''.join(f'{m} {r}\n' for m in range(36) for r in range(8192) if (b[(8192*m+r)//8]>>(r%8))&1))
full=bytearray(597872)
for commit,path in [('45e06efcb1b0071555410dacc85189a5444df106',f+'carrier-655-634/absolute-665319.json'),('82fab383bdcaab3436e4825b4af8b9c6728a1054',z+'short-domain/vector-1297-57-shared-pencil-mask.json'),('5b59b28491b639b8c7bf8ce6f4d3a82112b36728',f+'root-861356/native-1352-full-pair-exterior.json')]:
    r=read(commit,path);one=zlib.decompress(base64.b64decode(r['bitmask_zlib_base64']))
    assert sha(one)==r['bitmask_sha256'] and len(one)==len(full)
    for i,v in enumerate(one):full[i]|=v
assert sha(full)=='96274a76c69ba4c3b7fbfc0ad3f0c7c54dc9ee226bf1cdfb72e7e7790b445c04'
(args.output/'negative.u8').write_bytes(full)
print(json.dumps({'domain_sha256':sha(b),'conditional_cube_sha256':sha(full)}))
