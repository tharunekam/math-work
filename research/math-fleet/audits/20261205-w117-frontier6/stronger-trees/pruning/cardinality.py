"""Check every triple of the five original cells against a concrete verified source-only subproof."""
from pathlib import Path
import gzip,hashlib,itertools,json
D=Path(__file__).resolve().parent;R=D.parents[1];sha=lambda b:hashlib.sha256(b).hexdigest()
parent=json.loads((R/'extraction/generalized-original-guards.json').read_bytes())[0]['original'];allcuts={}
for dst in ['source-pattern-probes-extended.json','two-unclosed-triples.json']:
 for o in json.loads((D/dst).read_bytes()):
  if not o['result']['complete']:continue
  assert parent+o['extra']==o['guard'] and o['verification']['verified']
  f=D/o['packed'];blob=f.read_bytes();assert sha(blob)==o['packed_sha256'] and sha(gzip.decompress(blob))==o['raw_sha256']
  allcuts[tuple(o['extra'])]=dict(assumptions=o['extra'],receipt=dst,raw_sha256=o['raw_sha256'],packed_sha256=o['packed_sha256'],unit_conflicts=o['verification']['unit_conflicts'],joins=o['verification']['binary_resolutions'])
old=json.loads((R/'short-blockers/minimal-exclusions.json').read_bytes())[2];assert old['verified'] and old['query']==[222,238] and old['base_guard']==parent
b=(R/'short-blockers/query-2.ptree.gz').read_bytes();assert sha(b)==old['tree_sha256'] and sha(gzip.decompress(b))==old['raw_tree_sha256']
allcuts[(222,238)]=dict(assumptions=[222,238],receipt='prior short-blockers/minimal-exclusions.json row 2',raw_sha256=old['raw_tree_sha256'],packed_sha256=old['tree_sha256'],unit_conflicts=old['unit_conflicts'],joins=old['binary_resolutions'])
cells=(185,212,215,222,238);rows=[]
for x in itertools.combinations(cells,3):
 k=next((v for v in allcuts if set(v)<=set(x) and len(v)==2),None) or x
 rows.append(dict(triple=list(x),proof=allcuts[k]))
assert len(rows)==10
res=dict(cells=cells,maximum_red=2,under_parent=parent,formula_sha256=old['source_cnf_sha256'],distinct_proofs=len({r['proof']['raw_sha256'] for r in rows}),cover=rows)
(D/'five-cell-cardinality.json').write_text(json.dumps(res,indent=2)+'\n')
s='''import Init.Data.List.Count
import Init.Data.List.Lemmas

namespace Green17FrontierSix

/-- The eight hypotheses are the seven source-only forbidden triples and the shared forbidden pair. -/
theorem redCount_atMostTwo (a b c d e : Bool)
'''
vars=dict(zip(cells,'abcde'));block=[tuple(r['proof']['assumptions']) for r in rows];block=list(dict.fromkeys(block))
for k in block:
 tags=''.join(vars[v] for v in k);expr=' ∧ '.join(vars[v]+' = true' for v in k)
 s+='    (no_'+tags+' : ¬ ('+expr+'))\n'
s+='''    : [a,b,c,d,e].count true ≤ 2 := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> simp_all

#print axioms redCount_atMostTwo
end Green17FrontierSix
'''
(D/'F6FiveCellCardinality.lean').write_text(s)
print('ten triples,',len(block),'source-only exclusions')
