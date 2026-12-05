"""Verify each globally valid RUP clause, its irredundancy and exact Lean ticket independently."""
import gzip,hashlib,json,re,sys
from pathlib import Path
D=Path(__file__).resolve().parent;R=D.parent;sys.path.insert(0,str(R/'input'));from residual_rup import OriginalFormula,read_inputs
sha=lambda b:hashlib.sha256(b).hexdigest()
report=json.loads((D/'44-source-units.json').read_bytes());cuts=json.loads(gzip.decompress((D/'full-256-slices.json.gz').read_bytes()))
rows=read_inputs(R/'input/inputs')[0];oracle=OriginalFormula(rows)
codes=[]
for m,k in [(2,0),(16,38642)]:
 for delta in range(1,277//m+1):codes.extend(k+278*(delta-1)+a for a in range(278-m*delta))
codes+=list(range(43646,43788));assert len(rows)==len(codes)==21602;db=dict(zip(codes,rows))
s=(D/'F6AllTerminalUnits.lean').read_text()
assert not re.search(r'\b(sorry|admit|axiom|native_decide)\b',s)
assert sha(s.encode())==report['all_lean_sha256']
definitions=dict(re.findall(r'^def (unit\d+)Guard : List Lit := (.*)$',s,re.M));theorems={name:(int(n),int(bits)) for name,n,bits in re.findall(r'^theorem (unit\d+) : Excluded \1Guard :=\n  exclude_tree _ \(\.leaf (\d+) (\d+)\) \(by decide \+kernel\)$',s,re.M)}
assert len(definitions)==len(theorems)==44
total_steps=0;deletion_tests=0;sizes=[];redundant=[]
for rec in report['entries']:
 i=rec['slice'];start,end,extra,digest=cuts['cuts'][i];assert end-start==1 and digest==sha(bytes(2));g=rec['guard'];assert rec['full_input']==cuts['parent_original_guard']+extra and set(g)<=set(rec['full_input'])
 key='unit'+str(i);encoded=[(int(v)+1)*(1 if pol=='true' else -1) for v,pol in re.findall(r'\((\d+), *(true|false)\)',definitions[key])];assert encoded==g
 n,bits=theorems[key];assert (n,bits)==(rec['source_unit_rows'],int(rec['packed_ticket']));known=set(g)
 for k in range(n):
  word=bits&0x1ffffff;bits>>=25;c=db[word&65535];available=[x for x in c if -x not in known]
  if k+1==n:assert not available
  else:
   assert len(available)==1 and abs(available[0])-1==word>>16;known.add(available[0])
 assert not bits and oracle.propagate(g,[])[0] is not None
 for v in g:
  assert oracle.propagate([lit for lit in g if lit!=v],[])[0] is None;deletion_tests+=1
 if any(all(-v in g for v in row) for row in rows):redundant.append(i)
 sizes.append(len(g));total_steps+=n
assert not redundant and total_steps==report['total_original_rows'] and len(set(tuple(sorted(r['guard'])) for r in report['entries']))==44
keys=['unit'+str(r['slice']) for r in report['entries']]
assert 'def terminalGuards : List (List Lit) := ['+', '.join(k+'Guard' for k in keys)+']' in s and ''.join('consFamily '+k+' (' for k in keys)+'emptyFamily' in s
out=dict(verified=True,input_formula_sha256=report['original_formula_sha256'],partition_sha256=sha(gzip.decompress((D/'full-256-slices.json.gz').read_bytes())),source_sha256=sha(s.encode()),distinct_globally_source_unit_clauses=44,geometric_row_visits=total_steps,irreducible_single_deletions=deletion_tests,min_guard=min(sizes),max_guard=max(sizes),directly_subsumed_by_original_input=redundant,selector_uses_original_rows_only=True)
(D/'independent-units.json').write_text(json.dumps(out,indent=2)+'\n');print(out,flush=True)

