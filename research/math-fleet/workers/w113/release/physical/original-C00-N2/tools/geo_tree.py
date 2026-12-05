"""Cut a certified half-mass tree into genuine two-to-four-way Lean reductions.

Every extra premise names a subset of the 13 actual vertex weights. Positive
sides contain equality. The child signatures retain every ancestral condition.
"""
import json,re,subprocess,os,lzma
from pathlib import Path
here=Path(__file__).resolve().parent;ws=here.parents[1]
cell=int(os.environ.get('VEGA_REGION','12'))
if cell not in (0,4,8,12):raise ValueError('unexpected hard region')
group=cell//4+1
rid0=f'Erdos128.erdos_128.R2.H2.R2.H2.R1.H1.R1.H1.R1.H{group}.R1'
folder=ws/'vega113-compute/hosted-cells'/f'C{cell:02}'
negative_source=os.environ.get('VEGA_NEGATIVE00_SOURCE')
if negative_source and cell!=0:raise ValueError('the seven-vertex branch belongs to region 00')
target_number=2 if negative_source else 4
input_root=here/'original00' if negative_source else here
if negative_source:
 folder=Path(negative_source).resolve().parent
 rid0+='.H4.R1'

# Only the already-audited split topology is needed for the physical signatures.
# Reading its Lean context avoids materializing every rational certificate.
context=((folder/'chunks/H1C00NegativeContexts.lean') if negative_source else (folder/'modules'/f'H1C{cell:02}Contexts.lean')).read_text()
nodes={}
for line in context.splitlines():
 d=re.fullmatch(r'def l(\d+) : Linear 13 := !\[([^\]]+)\]',line)
 if d:
  i=int(d[1]);row=list(map(int,d[2].split(',')));assert len(row)==13 and set(row)<={-1,1}
  nodes.setdefault(i,{'id':i}) .update(kind='split',coefficients=row)
 t=re.fullmatch(r'def t(\d+) := AffineClosure.(positive|negative) t(\d+) l(\d+)',line)
 if t:
  i,j=int(t[1]),int(t[3]);assert j==int(t[4])
  nodes.setdefault(i,{'id':i,'kind':'affine_selector'})
  nodes[j]['nonnegative' if t[2]=='positive' else 'negative']=i
assert nodes[0]['kind']=='split' and all('nonnegative' in n and 'negative' in n for n in nodes.values() if n['kind']=='split')
# The original C00 refinement optionally preserves its all-ones context row
# with an internal split. Total mass is one, so only its positive child occurs.
mass_prefix = cell==0 and nodes[0]['coefficients']==[1]*13
start = nodes[0]['nonnegative'] if mass_prefix else 0

parent_source=(input_root/'reductions'/(rid0+'.lean')).read_text()
base=re.search(rf'^def H{target_number} : Prop :=\n(.*?)(?=\n\ntheorem main)',parent_source,re.M|re.S).group(1)
maskterm='fun (m : ℕ) => ∑ z : Fin 5 ⊕ Fin 8, if m.testBit (match z with | .inl i => i.val | .inr j => 5 + j.val) then w z else -w z'
def ns(a):return 'OMA.R_'+a.replace('.','_')
def maskof(i):
 row=nodes[i]['coefficients']
 assert set(row)<={-1,1} and len(row)==13
 return sum(1<<j for j,x in enumerate(row) if x==1)
def term(x):m,b=x;return (f'0 ≤ cut {m}' if b else f'cut {m} < 0')
def hypothesis(path):
 if not path:return base
 p,n=([m for m,b in path if b==v] for v in (True,False))
 clauses=[]
 if p:clauses.append('    (∀ m ∈ ('+str(p)+' : List ℕ), 0 ≤ cut m) →\n')
 if n:clauses.append('    (∀ m ∈ ('+str(n)+' : List ℕ), cut m < 0) →\n')
 marker='  ∀ w : Fin 5 ⊕ Fin 8 → ℝ,\n'
 return base.replace(marker,marker+f'    let cut := {maskterm}\n'+''.join(clauses))
def grouped(i):return [nodes[i]['nonnegative'],nodes[i]['negative']]
def branch_paths(i,path,expand):
 mask=maskof(i);out=[]
 for pos,c in zip([True,False],grouped(i)):
  prefix=path+[(mask,pos)]
  if c in expand:
   inner=maskof(c);out.extend((cc,prefix+[(inner,b)]) for b,cc in zip([True,False],grouped(c)))
  else:out.append((c,prefix))
 return out
def send(hnum,path,extra,depth,parent):
 ind='  '+'  '*depth
 pred={True:'≤',False:'<'}
 lines=[ind+'apply g'+str(hnum)+' w']
 for b in (True,False):
  masks=[m for m,t in path if t==b]
  if not masks:continue
  lines.append(ind+'· intro m hm')
  extra1=[(m,h) for m,t,h in extra if t==b]
  prior=[m for m,t in parent if t==b]
  if prior+list(m for m,_ in extra1)!=masks:raise ValueError((prior,extra1,masks))
  # An explicit finite membership disjunction keeps each inherited guard exact.
  lines.append(ind+'  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm')
  if len(masks)>1:lines.append(ind+'  rcases hm with '+' | '.join('rfl' for m in masks))
  else:lines.append(ind+'  subst m')
  for m in masks:
   h=next((h for m1,h in extra1 if m1==m),None)
   val=h or ('oldP' if b else 'oldN')+' '+str(m)+' (by decide)'
   lines.append(ind+('  · ' if len(masks)>1 else '  ')+'exact '+val)
 args=(['hseven'] if negative_source else [])+['h1','h2','l0','l3','l4','hn','hmass','hp','h10','h30','h43','hP','hD','hI']
 return '\n'.join(lines+[ind+'· exact '+a for a in args])+'\n'
def generate(i,path,target,number,expand=None):
 rid=target+'.R1';pns=ns(target.rsplit('.H',1)[0]);out='import OMAReductions.R_'+target.rsplit('.H',1)[0].replace('.','_')+'\n\n'
 out+='/-! Half-mass cuts on actual Vega13 vertex subsets. Each chosen half-space follows the verified endpoint certificate tree. -/\nnamespace '+ns(rid)+'\nopen scoped Classical\n\n'
 if expand is None:expand={v for v in grouped(i) if nodes[v]["kind"]=="split"}
 children=branch_paths(i,path,expand)
 for n,(j,p) in enumerate(children,1):out+=f'def H{n} : Prop :=\n'+hypothesis(p)+'\n\n'
 arrows=' → '.join('H'+str(j+1) for j in range(len(children)))
 out+='theorem main : '+arrows+' → '+pns+'.H'+str(number)+' := by\n  intro '+' '.join('g'+str(j+1) for j in range(len(children)))+' w '
 out+=('cut ' if path else '')+('oldP ' if any(b for _,b in path) else '')+('oldN ' if any(not b for _,b in path) else '')+('hseven ' if negative_source else '')+'h1 h2 l0 l3 l4 hn hmass hp h10 h30 h43 hP hD hI\n'
 if not path:out+='  let cut := '+maskterm+'\n'
 split=maskof(i);out+=f'  by_cases a : 0 ≤ cut {split}\n';idx=0
 for side,child in zip([True,False],grouped(i)):
  a='a' if side else '(lt_of_not_ge a)'
  if child in expand:
   mid=maskof(child);out+=f'  · by_cases b : 0 ≤ cut {mid}\n'
   for side2 in [True,False]:
    j,p=children[idx];idx+=1
    proof=send(idx,p,[(split,side,a),(mid,side2,'b' if side2 else '(lt_of_not_ge b)')],2,path)
    out+='    · '+proof[6:]
  else:
   j,p=children[idx];idx+=1;proof=send(idx,p,[(split,side,a)],1,path);out+='  · '+proof[4:]
 out+='\nend '+ns(rid)+'\n';return rid,out,children
if __name__=='__main__':
 rid,s,children=generate(0,[],rid0+'.H4',4)
 dest=here/'reductions'/(rid+'.lean');dest.write_text(s)
 print(rid,children,flush=True)
 k=subprocess.run(['python3','-I',str(ws/'verifier/upstream/tools/lint.py'),str(dest.relative_to(here)),str(ws/'verifier/upstream/data/catalog.json')],cwd=here,capture_output=True)
 d=json.loads(k.stdout);print(d['ok'],d['errors'],[len(h) for h in d.get('hypotheses',[])])
