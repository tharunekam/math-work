"""Preserve exact fourth-hit inputs and source digests for reproducible cross-method transposition."""
import argparse
import hashlib
import json
from pathlib import Path

p=argparse.ArgumentParser(description=__doc__)
p.add_argument('--cycles',type=Path,nargs=2,required=True)
p.add_argument('--generators',type=Path,required=True)
p.add_argument('--halves',type=Path,required=True)
p.add_argument('--out',type=Path,required=True)
a=p.parse_args()
a.out.mkdir(parents=True,exist_ok=True)
campaigns=[]
for folder in a.cycles:
    rows=[]
    for f in sorted(folder.glob('*.json')):
        raw=f.read_bytes();data=json.loads(raw)
        rows.append(dict(table=data['table'],seeds_sha256=data['seeds_sha256'],input_source=f.name,
                         source_file_sha256=hashlib.sha256(raw).hexdigest(),additional_rows=data['additional_rows']))
    campaigns.append(rows)
(a.out/'cycle-index.json').write_text(json.dumps(dict(campaigns=campaigns),indent=2)+'\n')
for path,keys,name in [(a.generators,['extra_four_column_rows','extra_five_column_rows'],'generators.json'),
                        (a.halves,['direct_extra_four','direct_extra_five'],'halves.json')]:
    raw=path.read_bytes();data=json.loads(raw)
    out={k:data[k] for k in ['source_sha256',*keys]}
    out.update(source_file=path.name,source_file_sha256=hashlib.sha256(raw).hexdigest())
    (a.out/name).write_text(json.dumps(out,indent=2)+'\n')
