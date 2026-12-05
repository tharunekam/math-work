"""Turn each tiny independently verified original postfix tree into a Lean sparse-RUP theorem."""
from pathlib import Path
import sys,gzip,hashlib,json,struct,collections
D=Path(__file__).resolve().parent;R=D.parents[2]
sys.path[:0]=[str(R),str(R/'input')]
from emit_dpll_kernel import origins,lit,lean_list
from residual_rup import OriginalFormula,replay,read_inputs
F,*_=read_inputs(R/'input/inputs');o=origins()
assert [tuple(c) for _,c in o]==F
engine=OriginalFormula(F);sha=lambda b:hashlib.sha256(b).hexdigest()
DOCS=json.loads((D/'six-new-historical-search.json').read_bytes())
header="import SparseCore\nnamespace Green17Bridge.F6SiblingClosure\nopen Sparse\nset_option maxRecDepth 100000\nset_option maxHeartbeats 8000000\n"
out=[header];records=[]
for k,src in enumerate(DOCS):
 g=src['guard'];B=len(F)+len(g);ins=[*F,*[(x,) for x in g]]
 tr=gzip.decompress((D/'six-new'/src['file']).read_bytes());assert sha(tr)==src['raw_sha256']
 tree=[]
 for p, in struct.iter_unpack('<H',tr):
  if p==0:tree.append(None)
  else:
   no=tree.pop();yes=tree.pop();tree.append((p,yes,no))
 assert len(tree)==1;st=[]
 def add(b,h):
  st.append(([-x for x in b],h));return B+len(st)
 def rec(n,b):
  if n is not None:
   pivot,l,r=n
   return add(b,[rec(l,b+[pivot]),rec(r,b+[-pivot])])
  conf,why,_=engine.propagate(g,b);assert conf and conf>0
  used=set();hs=[]
  def emit(i,sign=None):
   if i<=0 or i in used:return
   for v in ins[i-1]:
    if v!=sign:emit(why[-v],-v)
   used.add(i);hs.append(i)
  emit(conf);return add(b,hs)
 rec(tree[0],[]);replay(F,g,st)
 ref=sorted({h for _,hs in st for h in hs if h<=B})
 m={i:j+1 for j,i in enumerate(ref)}
 origins_used=[o[i-1][0] if i<=len(F) else '.guard '+lit(g[i-len(F)-1]) for i in ref]
 mapped=[(c,[m[h] if h<=B else len(ref)+h-B for h in hs]) for c,hs in st]
 sparse=[ins[i-1] for i in ref]
 for c,hs in mapped:
  vals=set(c)
  for ix,h in enumerate(hs):
   other=[x for x in sparse[h-1] if x not in vals]
   if not other:break
   assert len(other)==1;vals.add(-other[0])
  else:raise ValueError('incomplete trace')
  sparse.append(c)
 name=['External943', 'External945', 'Omitted483', 'Omitted484', 'Omitted485', 'Omitted486'][k];out.extend(['namespace '+name,'def cube : List (Literal Nat) := '+lean_list(lit(x) for x in g),'private def sourceRows : List Origin := '+lean_list(origins_used),'private def checkedSteps : List RUP.Step := '+lean_list('('+lean_list(lit(x) for x in c)+','+lean_list(map(str,hs))+')' for c,hs in mapped),'theorem excluded (f : Nat → Bool) (hf : counterexampleCNF.eval f = true) (hc : MatchesCube f cube) : False :=','  Sparse.exclude sourceRows cube checkedSteps (by decide +kernel) (by decide +kernel) f hf hc','end '+name, '#print axioms '+name+'.excluded'])
 records.append(dict(index=k,guard=g,source_sha256=sha(tr),terminal_conflicts=src['audit']['unit_conflicts'],distinct_source_origins=len(ref),hints=sum(len(hs) for _,hs in mapped),source_steps=mapped))
out.append('end Green17Bridge.F6SiblingClosure')
text='\n'.join(out)+'\n';(D/'F6SiblingClosure.lean').write_text(text)
(D/'six-new-sparse-traces.json').write_text(json.dumps(dict(lean_sha256=sha(text.encode()),records=records),separators=(',',':'))+'\n')
print('Concrete direct kernel source',len(records),len(text.encode()),sum(x['hints'] for x in records),[r['terminal_conflicts'] for r in records][:6])
