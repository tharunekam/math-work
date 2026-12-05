"""Exact single-row implication scores against a hash-bound historical root fact roster."""
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import argparse,json
from collect import shape,family

p=argparse.ArgumentParser();p.add_argument('roster',type=Path);p.add_argument('guards',type=Path);p.add_argument('out',type=Path);p.add_argument('--expected-excluded',type=int,required=True)
a=p.parse_args();raw=a.roster.read_bytes();g=a.guards.read_bytes();known=json.loads(raw);guards=json.loads(g)
assert len(known)==len(guards)==2191 and known.count(None)==a.expected_excluded
mask={i:0 for i in range(-278,279)}
alive=0
for i,row in enumerate(known):
 if row is None:continue
 s=set(row)
 assert set(guards[i])<=s and not any(-v in s for v in s) and 0 not in s
 alive|=1<<i
 for v in s:mask[v]|=1<<i
def members(x):
 while x:
  b=x&-x
  yield b.bit_length()-1
  x-=b
out=[];seen=set();stats={}
for r in sorted(family(shape,97)):
 for n in range(5,9):
  for c in combinations(r,n):
   if c in seen:continue
   seen.add(c)
   pref=[alive]
   for x in c:pref.append(pref[-1]&mask[x])
   cf=list(members(pref[-1]));post=alive;units={}
   for j in reversed(range(n)):
    x=c[j];missing=pref[j]&post&~(mask[x]|mask[-x])
    if missing:units.update({i:-x for i in members(missing)})
    post&=mask[x]
   if not cf and not units:continue
   out.append(dict(row=list(c),conflicts=cf,units=units))
out.sort(key=lambda x:(-len(x['row']),-len(x['conflicts']),-len(x['units']),x['row']))
for n in range(5,9):
 q=[x for x in out if len(x['row'])==n];stats[n]={'tested':sum(len(c)==n for c in seen),'productive_candidates':len(q),'rows_with_new_conflicts':sum(bool(x['conflicts']) for x in q),'case_ids_with_new_conflicts':sorted({i for x in q for i in x['conflicts']}),'new_unit_cases':sorted({i for x in q for i in x['units']})}
f=dict(known_roster_sha256=sha256(raw).hexdigest(),guards_sha256=sha256(g).hexdigest(),open=alive.bit_count(),stats=stats,candidates=out);a.out.write_text(json.dumps(f,separators=(',',':'))+'\n')
for n,st in stats.items():
 print(n,st['tested'],st['productive_candidates'],st['rows_with_new_conflicts'],len(st['case_ids_with_new_conflicts']),len(st['new_unit_cases']))
for x in out[:5]:print(x['row'],x['conflicts'],len(x['units']))
