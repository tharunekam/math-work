"""Emit small semantic unit-propagation proofs for each original RUP leaf; resolve its binary splits."""
import argparse
import json
import tempfile
from pathlib import Path
from emit_sparse_case import emit, make_rows, lean_list, literal

parser=argparse.ArgumentParser()
parser.add_argument('inputs',type=Path)
parser.add_argument('template',type=Path)
parser.add_argument('output',type=Path)
parser.add_argument('key',type=int)
parser.add_argument('batches',type=Path,nargs='+')
parser.add_argument("--import-core", action="store_true", help="Import SparseCore and emit into a case-specific namespace.")
options=parser.parse_args()
key=options.key
namespace=f"Green17Bridge.Sparse.Case{key}" if options.import_core else "Green17Bridge.Sparse"
record=next(r for f in options.batches for r in json.loads(f.read_bytes()) if r['ledger_index']==key)
cube=record['cube'];steps=record['steps'];rows=make_rows()+[(f'.guard {literal(v)}',[v]) for v in cube]
used=sorted({h for c,hs in steps for h in hs if h<=len(rows)})
with tempfile.TemporaryDirectory() as tmp:
 dst=Path(tmp)/'Sparse.lean'
 emit(options.inputs,options.batches,key,options.template,dst,options.import_core)
 s=dst.read_text()
s=s[:s.index(f'theorem replay{key}')]
s+="""/-- Derive each retained concrete clause from its semantic origin. -/
"""
for h in used:
 origin,cls=rows[h-1];xs=lean_list(map(literal,cls))
 s+=f"""private theorem row{h} (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube{key}) : CNF.Clause.eval f {xs} = true :=
  Origin.satisfied ({origin}) cube{key} f hs hg (by decide +kernel)

"""
def eq(v):return f"f {abs(v)-1} = {'true' if v>0 else 'false'}"
def head(j,branch):
 params=' '.join(f'(b{i} : {eq(v)})' for i,v in enumerate(branch))
 return f"private theorem node{j} (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)\n    (hg : MatchesCube f cube{key}) {params} : False := by\n"
branches=[]
for j,(c,hints) in enumerate(steps):
 branch=[-x for x in c];branches.append(branch);s+=head(j,branch)
 if max(hints)>len(rows):
  assert len(hints)==2
  left,right=[n-len(rows)-1 for n in hints]
  assert branches[left][:-1]==branch==branches[right][:-1] and branches[left][-1]==-branches[right][-1]
  x=abs(branches[left][-1])-1;lo,hi=(right,left) if branches[left][-1]>0 else (left,right)
  bs=' '.join(f'b{i}' for i in range(len(branch)))
  s+=f'  cases h : f {x} with\n  | false => exact node{lo} f hs hg {bs} h\n  | true => exact node{hi} f hs hg {bs} h\n\n'
  continue
 assigns={v:f'b{i}' for i,v in enumerate(branch)}
 for k,h in enumerate(hints):
  orig,cl=rows[h-1];assert not any(x in assigns for x in cl);left=[x for x in cl if -x not in assigns]
  assert len(left)==(k!=len(hints)-1)
  rewrites=[assigns[-x] for x in cl if -x in assigns]
  simp=', '.join(['CNF.Clause.eval']+rewrites)
  expr=f'simpa [{simp}] using (row{h} f hs hg)'
  if left:
   x=left[0];s+=f'  have h{k} : {eq(x)} := by {expr}\n';assigns[x]=f'h{k}'
  else:s+='  '+expr+'\n\n'
s+=f"""theorem excludes{key} (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hc : MatchesCube f cube{key}) : False :=
  node{len(steps)-1} f hs hc

#print axioms excludes{key}

end {namespace}
"""
options.output.write_text(s)
print(len(s.encode()),len(used),len(steps))
