"""Certify both endpoints via modular inverses of short row products."""
import argparse
import json
import math
import re
import subprocess
import sys
from pathlib import Path

parser=argparse.ArgumentParser()
parser.add_argument('anchor',type=Path)
parser.add_argument('out',type=Path)
parser.add_argument('--first',type=int,default=6)
args=parser.parse_args()
here=Path(__file__).resolve().parent
out=args.out
out.mkdir(parents=True,exist_ok=True)
source=out/'ordinary-row-data'
subprocess.run([sys.executable,str(here/'generate-endpoint-rows.py'),str(args.anchor),str(source)],check=True)
anchor=int(re.search(r'0x([0-9a-f]+)',args.anchor.read_text()).group(1),16)
span=760696
rows=json.loads((source/'endpoint-blocks.json').read_bytes())
certificate=[]
for row in rows[args.first:]:
 name=row['module']
 start,end=row['lo'],row['hi']
 text=(source/(name+'.lean')).read_text()
 labels=[int(v) for v in re.findall(r'\(\.one (\d+) ',text)]
 assert len(labels)==row['count'] and len(set(labels))==len(labels)
 product=math.prod(labels)
 a_inv=pow(anchor,-1,product)
 b_inv=pow(anchor+span,-1,product)
 assert (anchor%product*a_inv)%product==1 and ((anchor+span)%product*b_inv)%product==1
 text=text.replace('import EndpointSieve','import EndpointProduct')
 text=text.replace('open W388BitCover W388EndpointSieve','open W388BitCover W388EndpointProduct')
 prior=f'unit_block {start-1} {end-start} anchor (anchor + {span}) rows (by decide +kernel) (by decide +kernel)'
 replacement=f'unit_block_product {start-1} {end-start} anchor (anchor + {span}) rows\n    {a_inv:#x} {b_inv:#x}\n    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)'
 assert prior in text
 (out/(name+'.lean')).write_text(text.replace(prior,replacement))
 certificate.append({'module':name,'start':start,'end':end,'labels':len(labels),'product_bits':product.bit_length()})
(out/'product-endpoint-order.json').write_text(json.dumps([r['module'] for r in certificate],indent=2)+'\n')
(out/'product-endpoint-bounds.json').write_text(json.dumps(certificate,indent=2)+'\n')
print('product-certified numerical modules prepared',len(certificate),'max product bits',max(r['product_bits'] for r in certificate))
