"""Replay exact finite hyperplane obstructions; no floating point or solver needed."""
import base64,hashlib,json,lzma,runpy
from collections import Counter
from pathlib import Path
R=Path(__file__).resolve().parent
def archive(stem):
 meta=json.loads((R/(stem+'.json')).read_bytes())
 data=lzma.decompress(base64.b64decode((R/(stem+'.xz.b64')).read_bytes()))
 bag={};at=0
 for d in meta:
  b=data[at:at+d['bytes']];at+=d['bytes']
  assert d['path']not in bag and len(b)==d['bytes']and hashlib.sha256(b).hexdigest()==d['sha256']
  bag[d['path']]=b
 assert at==len(data)
 return bag
def main():
 src=archive('eight-results');observed=archive('heavy-results')
 models=[list(map(int,s.split()))for s in src['twelve-pair-sections.tsv'].decode().splitlines()]
 domain=src['twelve-pivot-domains.tsv'].decode().splitlines()
 layout=json.loads(observed['signed-subsystems.json'])
 rs=[json.loads(s)for s in observed['completed-heavy-duals.jsonl'].splitlines()]
 assert len(domain)==len(rs)==276 and [s['index']for s in rs]==list(range(len(rs)))
 verify=runpy.run_path(str(R/'check-heavy-dual.py'))['check'];tot=Counter();bad=Counter()
 for cell in rs:
  src=cell['source'];tot[src]+=1;bad[src]+=verify(cell,models,layout,domain,'completed')
 assert sum(bad.values())==112 and [k for k in sorted(tot)if tot[k]==bad[k]]==[2,3]
 print('PASS exact integer hyperplane contradictions for 112/276 pivots; all nine candidates fail on each of boards 2 and 3.')
if __name__=='__main__':main()
