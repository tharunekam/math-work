"""Produce a factored ordinary-Lean certificate from the strengthened native tree and geometric source rows."""
from pathlib import Path
import dataclasses,gzip,hashlib,json,struct,sys,time
D=Path(__file__).resolve().parent;R=D.parent
sys.path.insert(0,str(R/'input'))
from residual_rup import OriginalFormula,read_inputs
sha=lambda b:hashlib.sha256(b).hexdigest()
rows,_,_=read_inputs(R/'input/inputs');oracle=OriginalFormula(rows)
geom={}
for m,offset,sign in [(2,0,-1),(16,38642,1)]:
 for d in range(1,277//m+1):
  for a in range(278-m*d):geom[offset+278*(d-1)+a]=tuple(sign*(a+t*d+1) for t in range(m+1))
for d in range(1,140):geom[43645+d]=(-(279-2*d),-(279-d))
geom.update({43785:(-278,),43786:(-277,),43787:tuple(range(262,277))})
assert list(geom.values())==rows
codes=list(geom)
def leaf(g,path):
 cf,why,_=oracle.propagate(g,list(path));assert cf is not None and cf>0
 inputs=rows+[(x,) for x in g];seen=set();used=[]
 def visit(j,consequent=None):
  if j in seen or j==0:return
  seen.add(j)
  for l in inputs[j-1]:
   if l!=consequent:visit(why[-l],-l)
  if j<=len(rows):used.append(j-1)
 visit(cf);known=set(g)|set(path);cells=[]
 for j in used:
  free=[x for x in rows[j] if -x not in known]
  if not free:
   cells.append(codes[j]);break
  assert len(free)==1;v=free[0];known.add(v);cells.append(codes[j]+((abs(v)-1)<<16))
 else:raise ValueError('no final geometric conflict')
 n=0
 for x in reversed(cells):n=(n<<25)+x
 return len(cells),n
@dataclasses.dataclass
class Tree:
 split:int
 size:int
 leaves:int
 text:str
 yes:object=None
 no:object=None
def main(folder,maxrows):
 sub=D/folder;receipt=json.loads((sub/'receipt.json').read_bytes())
 src=gzip.decompress((sub/'proof.ptree.gz').read_bytes());assert sha(src)==receipt['proof_raw_sha256'];assert sha((R/'input/inputs/formula.cnf').read_bytes())==receipt['source_sha256']
 guard=receipt['guard'];ops=[v[0] for v in struct.iter_unpack('<H',src)];cur=len(ops)
 def build(path):
  nonlocal cur
  cur-=1;v=ops[cur]
  if not v:
   n,k=leaf(guard,path);return Tree(0,n,1,f'(.leaf {n} {k})')
  no=build(path+(-v,));yes=build(path+(v,));return Tree(v,yes.size+no.size,yes.leaves+no.leaves,f'(.split {v-1} '+yes.text+' '+no.text+')',yes,no)
 t=build(());assert cur==0 and t.leaves==receipt['independent_replay']['unit_conflicts']
 def atom(x):return '('+str(abs(x)-1)+','+('true' if x>0 else 'false')+')'
 base='F6Strength'+str(len(guard));ns='Green17FastPropagation.F6.Hinted.'+base
 guardtext='['+', '.join(map(atom,guard))+']'
 header=f'import F6HintedRows\nnamespace {ns}\nopen Green17FastPropagation Green17FastPropagation.F6\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\ndef guard : List Lit := {guardtext}\n'
 defs=[];joins=[];chunks=[]
 def branch(n,tag,path):
  nm='closed_'+(tag or 'root')
  g='guard'
  for lit in path:g='('+atom(lit)+' :: '+g+')'
  if n.size<=maxrows or n.split==0:
   ds=f'private def tape_{nm} : Tree := {n.text}\n\ntheorem {nm} : Excluded {g} :=\n  exclude_tree _ tape_{nm} (by decide +kernel)\n'
   defs.append(ds);chunks.append(dict(tag=tag,guard_path=list(path),rows=n.size,leaves=n.leaves));return nm
  y=branch(n.yes,tag+'y',path+(n.split,));q=branch(n.no,tag+'n',path+(-n.split,))
  joins.append(f'theorem {nm} : Excluded {g} :=\n  fork _ {n.split-1} {y} {q}\n')
  return nm
 root=branch(t,'',());assert sum(x['rows'] for x in chunks)==t.size
 end=f'\n#print axioms {root}\nend {ns}\n'
 outfile=sub/(base+'.lean');outfile.write_text(header+'\n'+'\n'.join(defs+joins)+end)
 pre=sub/(base+'Front.lean');pre.write_text(header+'\n'+defs[0]+'\n#print axioms closed_'+chunks[0]['tag']+'\nend '+ns+'\n')
 log=dict(source_formula_sha256=receipt['source_sha256'],tree_sha256=sha(src),lean_sha256=sha(outfile.read_bytes()),lean_bytes=outfile.stat().st_size,guard=guard,groups=len(chunks),total_leaves=t.leaves,geometric_rows=t.size,parts=chunks)
 (sub/'hinted-generation.json').write_text(json.dumps(log,indent=2)+'\n')
 print(folder,{k:v for k,v in log.items() if k not in ('parts','guard')},flush=True)
if __name__=='__main__':main(sys.argv[1],int(sys.argv[2]))
