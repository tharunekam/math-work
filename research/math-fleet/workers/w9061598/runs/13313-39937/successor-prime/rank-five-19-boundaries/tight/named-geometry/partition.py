from pathlib import Path
import json,collections,hashlib
p=Path(__file__).resolve().parent
rows={};stats=collections.Counter()
for f in sorted((p/'obstructions').glob('part-*.json')):
 v=json.loads(f.read_bytes());stats.update(v['counter'])
 for z in v['products']:
  prod=z['product'];factors=tuple(sorted(map(int,z['primeFactors'])))
  count=rows.setdefault(prod,{'factors':factors,'occurrences':0});assert factors==count['factors']
  count['occurrences']+=z['occurrences']
roots=[t for t,z in rows.items() if all(q%4!=3 for q in z['factors'])]
todo=set(rows)-set(roots);groups=[];owner={}
while todo:
 freq=collections.Counter(q for t in todo for q in rows[t]['factors'] if q%4==3)
 d=min(freq,key=lambda q:(-freq[q],q));covered={t for t in todo if d in rows[t]['factors']}
 tips=sorted({q for t in covered for q in rows[t]['factors']})
 groups.append(dict(d=str(d),tips=list(map(str,tips)),products=len(covered),occurrences=sum(rows[t]['occurrences'] for t in covered)))
 for t in covered:owner[t]=str(d)
 todo-=covered
out=p/'results'
(out/'obstruction-plan.json').write_text(json.dumps(dict(statistics=stats,unique=len(rows),roots=sorted(roots,key=int),characters=groups),indent=2)+'\n')
(out/'assignments.json').write_text(json.dumps([[t,[str(v) for v in z['factors']],z['occurrences'],owner.get(t)] for t,z in sorted(rows.items(),key=lambda q:int(q[0]))],separators=(',',':'))+'\n')
(out/'characters-input.txt').write_text(''.join(' '.join([g['d'],str(len(g['tips'])),*g['tips']])+'\n' for g in groups))
for i,g in enumerate(groups):
 f=out/f'batch-{i%5}.txt'
 if i<5:f.write_text('')
 with f.open('a') as h:print(' '.join([g['d'],str(len(g['tips'])),*g['tips']]),file=h)
print('groups',len(groups),'roots',roots,'unique',len(rows))
