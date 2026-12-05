"""Rebind W93's verified geometric adapter and W140's selected geometric rule decoder to the registered W245 H2. Check every clause and RUP parent during rendering."""
from pathlib import Path
import os,sys,gzip,hashlib,importlib.util,re,json,subprocess,collections,math
from types import SimpleNamespace
here=Path(__file__).resolve().parent
case=here.parent
pool=here/'w140/alternatives/rule-pool-8/reproduce'
solver=case/'solver'
sys.path[:0]=[str(solver),str(pool)]
import geometric_cnf
def load(name,p):
 s=importlib.util.spec_from_file_location(name,p);m=importlib.util.module_from_spec(s);sys.modules[name]=m;s.loader.exec_module(m);return m
original=load('direct_renderer',solver/'donor/render_w140.py')
assert hashlib.sha256((case/'input/parent.lean').read_bytes()).hexdigest()=='30fd9b1c698b8d66c10f7846772c2498032ff37d652804716960b685ebd8704d'
# Adapt only the case binding to the imported official H2 definition and seven signs.
from inspect import getsource
code=getsource(original.transform_reference).replace("def H1 : Prop :=", "def H2 : Prop :=").replace(" + '.H1'", " + '.H2'").replace(" + '.H1 :='", " + '.H2 :='").replace('Finite H1 of', 'Finite H2 of').replace('This W140 proof uses', 'This W245 proof uses')
exec(code,original.__dict__)
original.ROOT=solver
original.TARGET=original.TARGET[:-2]+'H2'
target=original.TARGET
cnf_vars,cnf_rows=geometric_cnf.instance()
cnf=('p cnf %d %d\n'%(len(cnf_vars),len(cnf_rows))+''.join(' '.join(map(str,c))+' 0\n' for _,c in cnf_rows)).encode()
assert hashlib.sha256(cnf).hexdigest()=='5cdc83cb21bbfe16b34d3af9d89c050d979ef0b033f02b713cc92ce0f9575ea0'
def memfile(data):
 fd=os.memfd_create('w245-1040-render');os.write(fd,data);return fd,Path('/proc/self/fd/'+str(fd))
trace=solver/'seed13.lrat.gz'; trace_raw=gzip.decompress(trace.read_bytes())
assert hashlib.sha256(trace_raw).hexdigest()=='965027bca8d64c51d2e529d53ceaaca80a715f1ea31130933650303cc592fb25'
w93=here/'w93'; template_path=next((w93/'proofs').glob('*.lean'))
assert hashlib.sha256(template_path.read_bytes()).hexdigest()=='a54f8f786691aebd4417c28b8680467b42e1a58cc816d94bf9c7769b0926530a'
template=original.transform_reference(template_path.read_text(),case/'input/parent.lean')
trim=load('w245_trim',w93/'replay/trim.py')
fd,txt=memfile(trace_raw)
variables,allrows,base,steps=trim.trim_lrat(txt)
os.close(fd)
ids=base+[j for j,_,_ in steps];pos={j:i for i,j in enumerate(ids)}
clauses=[allrows[j-1][1] for j in base]+[c for _,c,_ in steps]
used=sorted({abs(x) for c in clauses for x in c});var={v:i for i,v in enumerate(used)}
rows=[[2*var[abs(x)]+(x>0) for x in c] for c in clauses]
reasons=[[pos[j] for j in h] for _,c,h in steps]
assert len(base)==7861 and len(steps)==8930
import build,encoding
rules='\n'.join(build.numeric_rules(cnf,[i-1 for i in base],clauses))
lits='\n'.join(build.numeric_literals(rows[len(base):]))
replay=(pool/'Replay.lean.in').read_text(); prelim=template[:template.index('def lit0 :')]
# Geometric source uses the verified W93 pattern recognizer over every selected input row.
geo=template[template.index("namespace W93Geom"):template.index("set_option maxRecDepth 50000 in\nset_option maxHeartbeats 0 in\ndef source")]
atom_codes=[256*a+16*b+c+4096*(typ=='auxiliary') for vi in used for typ,a,b,c in [variables[vi-1]]]
geo,n=re.subn(r"(?m)^def physical : Array Nat := #\[.*\]$",original.ar('physical',atom_codes),geo);assert n==1
geom_tail=template[template.index('namespace W93Bridge'):]
common=template[template.index('def rowOK ('):template.index('set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\ndef slice')]
def span(lo,hi,stride,pred,name,checked,join):
 ns=[];out=[]
 for start in range(lo,hi,stride):
  stop=min(hi,start+stride);alias=f'{name}{start}';out.append(f'set_option maxRecDepth 50000 in\nset_option maxHeartbeats 0 in\ntheorem {alias} : {pred} {start} {stop} := {checked} (n := {stop-start}) (by decide +kernel)');ns.append(alias)
 while len(ns)>1:
  ns=[f'({join} {ns[i]} {ns[i+1]})' if i+1<len(ns) else ns[i] for i in range(0,len(ns),2)]
 return '\n'.join(out)+'\n',ns[0]
source_s,source_p=span(0,len(base),64,'SourceSlice','s','sourceChecked','sourceJoin')
geo+=source_s+f'''theorem finiteOutcome (h : W40Coloring.Coloring) (hp : W40Coloring.Packet h)
    (hu : W40Rules.UnitsHold h units) : W40Coloring.Outcome h := by
  apply Classical.byContradiction
  intro hn
  apply W93Proof.unsat (model h) (opposite h)
  exact fun i hi => sourceSound hp hn hu ({source_p} i (Nat.zero_le i) hi)
end W93Geom
'''+geom_tail
# Bind all decoder parameters before inserting any source data.
_,leaf_layers,split_histograms,_=encoding.paths(rows[len(base):])
leaf_fuel=max(leaf_layers)+1
split_fuel=max(length for freqs in split_histograms.values() for length,_ in encoding.book(freqs).values())+1
replay=replay.replace('readLiterals 17 0 0','readLiterals '+str(leaf_fuel)+' 0 0').replace('(literalDivides.getD m 0) 9 0 x','(literalDivides.getD m 0) '+str(split_fuel)+' 0 x')
even_mask=sum(1<<(2*i) for i in range(len(used)))
replay=replay.replace('      let bit := opp left.log2\n      if m.testBit bit then scan m acc rows\n      else scan (W93Rup.mark m bit) (j :: acc) rows',
    '      let mate := if left &&& '+hex(even_mask)+' = 0 then left >>> 1 else left <<< 1\n      if m &&& mate = 0 then scan (m ||| mate) (j :: acc) rows\n      else scan m acc rows')
def render(group,stride):
 sets=[sorted({j for hs in reasons[i:i+group] for j in hs}) for i in range(0,len(reasons),group)]
 pooltab='\n'.join(encoding.table('cache',[build.encode_set(p) for p in sets],32))
 w=replay.replace('7615',str(len(base))).replace('off / 8','off / '+str(group)).replace(' 309 (',' '+str(max(map(len,sets)))+' (').replace('propagate rows 80','propagate rows '+str(2*len(used)+1)).replace('@@RULES@@',rules).replace('@@LITERALS@@',lits).replace('@@POOLS@@',pooltab)
 s,h=span(len(base),len(ids),stride,'Slice','r','sliceOfCheck','joinSlices')
 last=len(ids)-1
 text=prelim+w+'\n'+common+s+f'''theorem unsat (p : Nat → Prop) (hop : ∀ l, p l → ¬ p (opp l)) (inputs : ∀ j, j < {len(base)} → W93Rup.Satisfied p (db j)) : False := by
  have hx := W93Rup.replay (last := {last}) hop inputs (fun i lo hi => {h} i lo (by omega)) {last} (by decide)
  have he : db {last} = [] := by decide +kernel
  rw [he] at hx
  obtain ⟨i,hi,_⟩ := hx; simp at hi
end W93Proof
'''+geo
 assert text.count('theorem OMA.solution :')==1 and ('OMA.R_'+target.rsplit('.',1)[0].replace('.','_')+'.H2 :=') in text
 return text,sets
if __name__=='__main__':
 for g in [16,17,18,20,24,32,48]:
  text,sets=render(g,32);size=len(text.encode());print(g,size,'maxpool',max(map(len,sets)),flush=True)
  if size<=524288:
   (here/'candidate.lean').write_text(text);(here/'layout.json').write_text(json.dumps(dict(group=g,stride=32,bytes=size,source_sha256=hashlib.sha256(text.encode()).hexdigest(),base_rows=len(base),steps=len(steps),hints=sum(map(len,reasons)),max_pool=max(map(len,sets)),max_clause=max(map(len,rows)))))
   break
