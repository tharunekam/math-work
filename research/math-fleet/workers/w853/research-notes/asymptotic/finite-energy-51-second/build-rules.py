import json,sys
from pathlib import Path
p=Path(__file__).resolve().parent;q=p/'saved';L=int(sys.argv[1]);rules={}
for f in sorted(q.glob(f'branch-forms-{L}-*.json')):
 for r in json.loads(f.read_text()):
  pr=tuple(r['pr'])
  if pr in rules:assert rules[pr]==r
  rules[pr]=r
out=q/f'rules-{L}.txt';tmp=out.with_suffix('.pending')
with tmp.open('w') as t:
 print(len(rules),file=t)
 for pr,r in sorted(rules.items()):
  F=[] if r['strict'] else r['forms']
  assert r['strict']==(256*51*51*r['lower']>10**9*L) or not F
  print(len(pr),int(r['strict']),len(F),*pr,file=t)
  for v in F:assert len(v['coeff'])==51;print(v['offset'],*v['coeff'],file=t)
tmp.replace(out);print('rules',len(rules),sum(r['strict'] for r in rules.values()))
