"""Build a compact source-row binary proof directly from an immutable original DPLL tree."""
import argparse,gzip,hashlib,itertools,json,struct,sys
from pathlib import Path
D=Path(__file__).resolve().parent;R=D.parent
sys.path.insert(0,str(R/'input'))
from residual_rup import read_inputs,OriginalFormula,replay
rows,_,_=read_inputs(R/'input/inputs');oracle=OriginalFormula(rows)
sha=lambda b:hashlib.sha256(b).hexdigest()
codes=[]
for span,base,sgn in [(2,0,-1),(16,38642,1)]:
 for d in range(1,277//span+1):
  for a in range(278-span*d):
   assert rows[len(codes)]==tuple(sgn*(a+t*d+1) for t in range(span+1));codes.append(base+278*(d-1)+a)
for d in range(1,140):
 assert rows[len(codes)]==(-(279-2*d),-(279-d));codes.append(43646+d-1)
codes += [43785,43786,43787];assert len(codes)==len(rows)
def closure(cube):
 conflict,facts,_=oracle.propagate(cube,[]);assert conflict is None;return set(facts)
def minimum(full):
 required=[x for x in full if x not in closure([l for l in full if x!=l])]
 saturated=closure(required);extra=[x for x in full if x not in saturated];goal=set(full)
 for k in range(1+len(extra)):
  picked=[c for c in itertools.combinations(extra,k) if goal<=closure(required+list(c))]
  if picked:return [v for v in full if v in required+list(picked[0])], dict(necessary=required,other_choices=extra,minimum_additions=picked,extra_cardinality=k)
 raise AssertionError
def reason(guard,path):
 cf,why,_=oracle.propagate(guard,path);assert cf is not None and cf>0
 inputs=rows+[(x,) for x in guard];seen=set();hints=[]
 def emit(ix,conseq=None):
  if not ix or ix in seen:return
  seen.add(ix)
  for l in inputs[ix-1]:
   if l!=conseq:emit(why[-l],-l)
  if ix<=21602:hints.append(ix-1)
 emit(cf)
 known=set(path+guard)
 for j,ix in enumerate(hints):
  possible=[l for l in rows[ix] if -l not in known]
  if not possible:return [codes[h] for h in hints[:j+1]]
  assert len(possible)==1,(ix,path,possible);known.add(possible[0])
 raise AssertionError
def pack(name):
 directory=D/name;directory.mkdir(exist_ok=True)
 prior=json.loads((R/'complete-checked'/(name+'-verified.json')).read_text())
 tape=(R/'complete-checked'/(name+'.ptree.gz')).read_bytes();assert sha(tape)==prior['tree_sha256']
 raw=gzip.decompress(tape);assert sha(raw)==prior['raw_tree_sha256']
 ops=[x[0] for x in struct.iter_unpack('<H',raw)];begins=[]
 for i,v in enumerate(ops):begins.append(i if v==0 else begins[begins[i-1]-1])
 assert begins[-1]==0
 full=prior['guard'];guard,exist=minimum(full);proofs={}
 for x in full:
  if x not in guard:
   cube=guard+[-x];st,_=oracle.proof(cube,0,1);assert st;replay(rows,cube,st);proofs[str(x)]=st[0][1]
 stats={'leaves':0,'forks':0,'rows':0,'max_depth':0}
 def visit(i,path):
  v=ops[i];stats['max_depth']=max(stats['max_depth'],len(path))
  if not v:
   xs=reason(guard,path);stats['leaves']+=1;stats['rows']+=len(xs);return '(.leaf ['+','.join(map(str,xs))+'])'
  assert v not in path+guard and -v not in path+guard
  stats['forks']+=1
  blue=i-1;red=begins[blue]-1
  return f'(.split {v-1} '+visit(red,path+[v])+' '+visit(blue,path+[-v])+')'
 tree=visit(len(ops)-1,[])
 assert stats['leaves']==prior['unit_conflicts'] and stats['forks']==prior['binary_resolutions']
 crit=f'''
namespace Green17FastPropagation.F6.{name}
open Green17FastPropagation Green17FastPropagation.F6
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def guard : List Lit := ['''+', '.join(f"({abs(x)-1}, {'true' if x>0 else 'false'})" for x in guard)+']\nprivate def certificate : Certificate := '+tree+f'''

theorem closed : Excluded guard :=
  exclude_certificate guard certificate (by decide +kernel)

#print axioms closed
end Green17FastPropagation.F6.{name}
'''
 source='import F6DecisionTree\n'+crit;fp=directory/'CompactCase.lean';fp.write_text(source)
 record=dict(name=name,prior_tree_sha256=prior['tree_sha256'],prior_raw_sha256=prior['raw_tree_sha256'],original_formula_sha256=prior['source_cnf_sha256'],frontier_sha256=prior['source_frontier_sha256'],original=full,reduced=guard,minimal_search=exist,reduction_rup_proofs=proofs,original_replay=stats,lean_source_bytes=len(source.encode()),lean_source_sha256=sha(source.encode()))
 (directory/'generation.json').write_text(json.dumps(record,indent=2)+'\n')
 print(name,len(full),'to',len(guard),stats,len(source.encode()),record['lean_source_sha256'],flush=True)
for a in sys.argv[1:]:pack(a)
