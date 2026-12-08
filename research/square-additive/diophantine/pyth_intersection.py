"""Check every nontrivial four-product equality in generated Pythagorean-direction intersections."""
import argparse
from collections import defaultdict
from fractions import Fraction as F
from pathlib import Path
import gzip
import hashlib
import json
import subprocess
import time
from asymmetric_report import certificate
from catalog_external_seeds import normalize
from exotic_d1 import root
from transpose_search import rational_square

p=argparse.ArgumentParser(description=__doc__);p.add_argument('--index',type=Path,required=True);p.add_argument('--values',type=Path,required=True)
p.add_argument('--bin',type=Path,required=True);p.add_argument('--out',type=Path,required=True);a=p.parse_args()
data=json.loads(a.index.read_bytes())
raw_values=defaultdict(set)
get=gzip.open if a.values.suffix=='.gz' else open
with get(a.values,'rt') as f:
    for line in f:
        i,j,y=line.split();raw_values[int(i)].add(F(y))
blocks=[];summary={};proof=[];near=[]
for q in data['pairs']:
    i=q['pair'];A,B=F(q['a']),F(q['b']);m=root(B/A)
    points={root(A*y) for y in raw_values[i]|{A,B}}
    points|={1/(m*t) for t in tuple(points)}
    assert all(t>0 and rational_square(1+t*t) and rational_square(1+(m*t)**2) for t in points)
    values=sorted(points);blocks.append(' '.join(map(str,[i,m,len(values),*values]))+'\n')
    summary[i]=dict(pair=i,intersection=len(values),multiplier=str(m))
start=time.monotonic();args=[a.bin.resolve()]
raw=Path(str(a.out)+'.raw')
with raw.open('wb') as log:subprocess.run(args,input=''.join(blocks).encode(),stdout=log,check=True)
for line in raw.read_text().splitlines():
    tag,*vals=line.split();i=int(vals[0])
    if tag=='group':
        n,np,nc,nf=map(int,vals[1:]);assert n==summary[i]['intersection']
        summary[i].update(product_pairs=np,fingerprint_collisions=nc,exact_product_collisions=nf);continue
    z,x,w,t=map(F,vals[1:]);assert z!=x and z*x!=1 and w!=t and w*t!=1
    left=sorted({z,1/z,x,1/x});right=sorted({w,1/w,t,1/t});C=z
    assert all(rational_square(y/C) for y in [*left,*right])
    rr=[F(0),*[C/y for y in left]];cc=[F(0),*[C*y for y in right]]
    assert all(rational_square(i+j) for i in rr for j in cc)
    if tag=='five':
        out=certificate(rr,cc);proof.append(out);print('FIVE',json.dumps(out),flush=True)
    else:
        assert tag=='near' and len(rr)==4 and len(cc)==5
        near.append(normalize(cc,rr,dict(source='Pythagorean product equality',pair=i)))
res=dict(source_index_sha256=hashlib.sha256(a.index.read_bytes()).hexdigest(),groups=list(summary.values()),
         height_file_sha256=hashlib.sha256(a.values.read_bytes()).hexdigest(),seconds=time.monotonic()-start,
         witnesses=proof,near=len(near),raw_sha256=hashlib.sha256(raw.read_bytes()).hexdigest())
Path(str(a.out)+'.json').write_text(json.dumps(res,indent=2)+'\n')
Path(str(a.out)+'.seeds.json').write_text(json.dumps(near,indent=2)+'\n')
print(sum(x['product_pairs'] for x in summary.values()),'nontrivial candidates',len(near),'near',len(proof),'five')
