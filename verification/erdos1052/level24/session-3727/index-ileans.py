from pathlib import Path
import json,time
r=Path('/tmp/3727-runtime');out=r/'results';flat=r/'flat';lib=Path('/workspace/scratch/6f9bb6004939/pinned-native/lean-4.33.1-linux/lib/lean');todo=['Mathlib.Data.Nat.Factorization.Basic','Mathlib.Data.Nat.Factors','Mathlib.Data.Nat.ModEq','Mathlib.Tactic.Ring','Mathlib.Algebra.BigOperators.Group.Finset.Piecewise','Mathlib.Tactic.NormNum','Mathlib.Data.Nat.Squarefree','Mathlib.Algebra.BigOperators.Ring.Finset','Mathlib.NumberTheory.Divisors'];seen=set();symbols={};miss=[];size=0;start=time.monotonic()
while todo:
 n=todo.pop()
 if n in seen:continue
 seen.add(n);parts=[x.removeprefix('«').removesuffix('»') for x in n.split('.')];rel=Path(*parts).with_suffix('.ilean');p=flat/rel
 if not p.is_file():p=lib/rel
 if not p.is_file():miss.append(n);continue
 raw=p.read_bytes();size+=len(raw);j=json.loads(raw)
 for name in j['decls']:symbols[name]=n
 for raw_key in j['references']:
  key=json.loads(raw_key).get('c')
  if key:symbols[key['n']]=key['m']
 for item in j['directImports']:
  if item[0] not in seen:todo.append(item[0])
with (out/'ilean-ownership.tsv').open('w') as f:
 for name,module in sorted(symbols.items()):f.write(module+'\t'+name+'\n')
(out/'ilean-modules.txt').write_text('\n'.join(sorted(seen))+'\n');report={'scope':'Lightweight symbol ownership hints only. Every returned declaration is subsequently read from an actual pinned compiled artifact.','visited':len(seen),'symbols':len(symbols),'missingIlean':miss,'metadataBytes':size,'elapsed':round(time.monotonic()-start,2)};(out/'ilean-index.json').write_text(json.dumps(report,indent=2)+'\n');print({k:(len(v) if isinstance(v,list) else v) for k,v in report.items()})
