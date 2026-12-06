"""Recover matching square ancestors before the N=100 tile-label ceiling is imposed."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

parser=argparse.ArgumentParser()
parser.add_argument('--input-dir',type=Path,required=True,help='directory with load_corpus.py and full-mask-manifest.json')
parser.add_argument('--git-dir',type=Path,required=True)
parser.add_argument('--anchors',type=Path,required=True)
parser.add_argument('--output',type=Path,required=True)
args=parser.parse_args()
sys.path.insert(0,str(args.input_dir.resolve()))
from load_corpus import inventories
os.environ["GIT_NO_LAZY_FETCH"]="1"
manifest=json.loads((args.input_dir/"full-mask-manifest.json").read_bytes())
anchor_bytes=args.anchors.read_bytes()
assert hashlib.sha256(anchor_bytes).hexdigest()=='260abca215397e1a7b93b1258caaf2252b8e97a6a50ac896ee5a3e59b8c606ca'
control=json.loads(anchor_bytes)
sides={v for pair in control['pairs'] for v in pair}
wanted={s*s:s for s in sides};hits={s:{} for s in sides}
lut=[[sum(k*(k+1) for k in range(8*i+1,8*i+9) if b>>(k-8*i-1)&1) for b in range(256)] for i in range(36)]
extras=control['extension_source_blobs']
sources=manifest['files']+[{'blob':sha,'decoder':'free-frames'} for sha in extras]
for j,source in enumerate(sources):
    sha=source['blob'];blob=subprocess.check_output(['git','--git-dir='+str(args.git_dir),'cat-file','blob',sha])
    assert hashlib.sha1(b'blob '+str(len(blob)).encode()+bytes([0])+blob).hexdigest()==sha
    if j<len(manifest['files']):
        rows=inventories(source,blob)
    else:
        rows=(int(row[0].split('/')[2],16) for row in json.loads(blob)['squares'])
    count=0
    for index,mask in enumerate(rows):
        count+=1
        length=(mask.bit_length()+7)//8
        assert length<=len(lut)
        area=sum(lut[i][byte] for i,byte in enumerate(mask.to_bytes(length,'little')))
        if area in wanted:hits[wanted[area]].setdefault(mask,[j,index])
    if 'rows' in source:assert count==source['rows']
for s in sides:
    actual={format(m,'x') for m in hits[s] if m.bit_length()<=100}
    assert actual==set(control['sides'][str(s)])
data={'pairs':control['pairs'],'sources':sources,'countOriginalSources':len(sources),
      'control':'all 30,610 named small-square masks reconstructed exactly at label ceiling 100',
      'ancestors':{str(s):[[format(m,'x'),j,i] for m,(j,i) in sorted(hits[s].items())] for s in sorted(sides)}}
args.output.write_bytes(gzip.compress((json.dumps(data,separators=(',',':'))+'\n').encode(),mtime=0))
print(json.dumps({s:[len(hits[s]),sum(m.bit_length()<=100 for m in hits[s])] for s in sorted(sides)}))
