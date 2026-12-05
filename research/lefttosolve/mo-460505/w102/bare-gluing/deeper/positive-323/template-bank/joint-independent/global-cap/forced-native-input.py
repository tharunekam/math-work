"""Prepare the local signed geometric tests using physically validated native rows."""
from pathlib import Path
import json,sys
src,point,out=map(Path,sys.argv[1:])
front=json.loads(src.read_bytes());case=json.loads(point.read_bytes())
def numeric(values):
 t=0
 for x in values:t=3*t+x
 return t
bose=[3*numeric(r)+z for r in case['catalogue']['rows']for z in range(3)]
with out.open('w')as f:
 def row(xs):f.write(' '.join(map(str,xs))+'\n')
 row(bose);row([len(front['bare'])]+[x for v in front['bare'] for x in v]);row([len(front['follow'])])
 for r in front['follow']:
  row([r['support'],r['signed_id'],len(r['new_native_facts']),len(r['forced_signed_orbits'])])
  row(r['projective_host']);row([x for v in r['new_native_facts']for x in v]);row([x for v in r['forced_signed_orbits']for x in v])
