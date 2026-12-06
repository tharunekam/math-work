import json
from pathlib import Path
rows=[json.loads(line) for line in Path('mod1705.ndjson').read_text().splitlines()]
base=json.loads(Path('mod55-projections.json').read_text())
assert len(rows)==len(base)==36
phase31=[set(),set()]
phase61=[set(),set()]
total=[0,0]
inc=[0,0]
case55=[0,0]
for i,row in enumerate(rows):
 h,g=divmod(i,6)
 assert (h,g)==(row['h'],row['g'])
 a,b=h%3!=0,g%3!=0
 if not a and not b:
  assert not row['outcomes']
  continue
 parity=int(a and b)
 exc=[j for j,v in enumerate(base[i]['r']) if v==6]
 case55[parity]+=len(exc)
 rs=row['outcomes']
 assert len(rs)==31*len(exc)
 assert len(set(r['n31'] for r in rs))==len(rs)
 for r in rs:
  n=r['n31']
  assert n%55 in exc and 0<=n<1705 and r['support']>=6
  if r['support']==6:
   phase31[parity].add(n)
   inc[parity]+=1
   assert len(set(x[0] for x in r['n61']))==len(r['n61'])
   for m,bound in r['n61']:
    assert 0<=m<104005 and m%1705==n and 5286<=bound
    phase61[parity].add(m)
    total[parity]+=1
for p in range(2):
 print(json.dumps(dict(parity=p,phase_cases_55=case55[p],phase_cases_1705=inc[p],phase_cases_104005=total[p],exceptional_1705=sorted(phase31[p]),exceptional_104005=sorted(phase61[p]),min7_classes_104005=104005-len(phase61[p])),separators=(',',':')))
