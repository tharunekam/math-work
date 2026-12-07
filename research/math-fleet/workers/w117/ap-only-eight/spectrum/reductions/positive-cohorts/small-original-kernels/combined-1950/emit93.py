#!/usr/bin/env python3
"""Emit the positive-LRAT proof that 98 original-source consequences entail the 93 stronger upper-frontier blockers."""
import hashlib,json,sys
from pathlib import Path
root=Path(__file__).resolve().parent
data=json.loads((root/'basis.json').read_text())
roster=json.loads((root/'roster-copy.json').read_text()) if (root/'roster-copy.json').is_file() else json.loads(Path(sys.argv[1]).read_text())
original=[]
for m,p in [(2,-1),(16,1)]:
 for d in range(1,277//m+1):
  for a in range(1,279-m*d):original.append([p*(a+t*d) for t in range(m+1)])
for d in range(1,140):original.append([-(279-2*d),-(279-d)])
original.extend([[-278],[-277],list(range(262,277))])
def emitrow(r):return ' '.join(map(str,r))+' 0\n'
def dimacs(n,rs):return f'p cnf {n} {len(rs)}\n'+''.join(map(emitrow,rs))
assert hashlib.sha256(dimacs(278,original).encode()).hexdigest()==data['original_sha256']
prior=[list(map(int,s.split()[:-1])) for s in (root/'prior-90.cnf').read_text().splitlines() if s and not s.startswith(('p','c'))]
assert len(prior)==90
rows=original+prior+[[-x for x in roster[i]] for i in data['delta']]
groups=data['groups'];assert len(rows)==21700 and len(groups)==93
selectors=list(range(279,279+len(groups)));rows.append(selectors);cover=len(rows);supports=[]
for s,b in zip(selectors,groups):
 ids=[]
 for x in b['short']['guard']:
  rows.append([-s,x]);ids.append(len(rows))
 supports.append(ids)
formula=dimacs(selectors[-1],rows);lines=[]
def append(clause,hs):
 assigned=set(-x for x in clause)
 for j,k in enumerate(hs):
  rr=rows[k-1]
  assert not any(x in assigned for x in rr),(k,clause)
  v=[x for x in rr if -x not in assigned]
  if j==len(hs)-1:assert not v,(k,v,clause)
  else:assert len(v)==1,(k,v,clause);assigned.add(v[0])
 rows.append(clause);expr=(' '.join(map(str,clause))+' ') if clause else ''
 lines.append(str(len(rows))+' '+expr+'0 '+' '.join(map(str,hs))+' 0\n');return len(rows)
target=[append([-x for x in g['short']['guard']],g['short']['hints']) for g in groups]
killed=[append([-s],h+[k]) for s,h,k in zip(selectors,supports,target)]
append([],killed+[cover]);(root/'all-93.cnf').write_text(formula);tape=''.join(lines);(root/'all-93.lrat').write_text(tape)
result={'canonical_original_rows':21602,'named_source_premises':98,'physical_maximal_subtrees':93,'covered_historical_roots':sum(g['last']-g['first']+1 for g in groups),'strict_positive_additions':len(lines),'strict_positive_hints':sum(len(l.split(' 0 ')[1].split())-1 for l in lines),'dimacs_sha256':hashlib.sha256(formula.encode()).hexdigest(),'lrat_sha256':hashlib.sha256(tape.encode()).hexdigest(),'last_empty_id':len(rows)}
(root/'external-inputs.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result))
