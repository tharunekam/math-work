"""Produce the exact 531-model table and replayable archive for its 397 new all-height proofs."""
from pathlib import Path
from collections import Counter
from zipfile import ZipFile,ZIP_DEFLATED
import json,gzip,hashlib
root=Path(__file__).resolve().parent
rankrows={tuple(z['abc']):z for f in root.glob('prescribed-rank-0-*.jsonl') for z in map(json.loads,f.open())};extra=json.loads((root/'prescribed-rank-missing.json').read_text());rankrows[tuple(extra['abc'])]=extra
verified={tuple(z['abc']):z for f in root.glob('prescribed-verified-*.jsonl') for z in map(json.loads,f.open())};assert set(rankrows)==set(verified) and len(verified)==397
half=json.loads((root/'prescribed-half.json').read_text());assert [(abc,z['rank']-z['kummer_lower']) for abc,z in verified.items() if z['kummer_lower']!=z['rank']]==[(tuple(half['abc']),1)]
screen={tuple(a):hits for a,hits in map(json.loads,(root.parent/'prescribed'/'screen.jsonl').open())};old=json.loads((root/'census-positive-inputs.json').read_text())['models'];rows={tuple(r['coefficients']):{'abc':r['coefficients'],'rank':r['rank'],'exponent':r['upper_exponent'],'marks':[[int(x),int(y)] for x,y in r['marks']]} for r in old if tuple(r['coefficients']) in screen};assert len(rows)==134
for abc,v in verified.items():
 assert abc not in rows; rows[abc]={k:v[k] for k in ['abc','rank','exponent','marks']}
assert set(screen)==set(rows)
for abc,v in rows.items(): assert set(screen[abc])<=set(x for x,y in v['marks'])
def make_table(r):
 return dict(curves=len(r),counts=dict(sorted(Counter(len(v['marks']) for v in r).items())),ranks=dict(sorted(Counter(v['rank'] for v in r).items())),maximum_exponent=max(v['exponent'] for v in r))
summary=dict(all_531=make_table(list(rows.values())),new_397=make_table(list(verified.values())),norm_candidates_397=sum(v['norm_candidates'] for v in verified.values()),models=[rows[k] for k in sorted(rows)]);(root/'prescribed-complete.json').write_text(json.dumps(summary,separators=(',',':'))+'\n')
with ZipFile(root/'prescribed-certificates.zip','w',compression=ZIP_DEFLATED,compresslevel=7) as archive:
 for basename in ['prescribed-complete.json','prescribed-half.json','prescribed-rank-missing.json','prescribed-height-inputs.json','prescribed-last-inputs.json','prescribed-finish-inputs.json']:
  archive.write(root/basename,basename)
 for f in sorted([*root.glob('prescribed-rank-0-*.jsonl'),*root.glob('prescribed-verified-*.jsonl')]): archive.write(f,f.name)
 for abc in sorted(verified):
  name='-'.join(map(str,abc))+'.json.gz'
  for folder in ['prescribed-lattices','prescribed-projections']:
   path=root/folder/name;archive.write(path,folder+'/'+name)
zipdata=(root/'prescribed-certificates.zip').read_bytes();print({k:v for k,v in summary.items() if k!='models'},len(zipdata),hashlib.sha256(zipdata).hexdigest())
