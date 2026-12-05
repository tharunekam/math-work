"""Render complete independent endpoint-row proofs over a proposed four-child registered reduction."""
from pathlib import Path
import gzip,json,re,sys,hashlib
from endpoint_cases import Q,CERT,OUT,scenario
from central_search import SPLIT,exact_source
N=CERT/'native';sys.path.insert(0,str(N));import render as official
from certify import replay
PARENT='Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2'
R=PARENT+'.R1';NS='OMA.R_'+R.replace('.','_');PRE='OMA.R_'+PARENT.rsplit('.',1)[0].replace('.','_')
KEYS=['H2-FF','H2-FT','H2-TF','H2-TT']

def reduction():
 original=exact_source(SPLIT);snippet=original[original.index('def H2 : Prop :='):].split('\n\n',1)[0]
 blocks=[]
 for i,k in enumerate(KEYS,1):
  a,b=[str(v=='T').lower() for v in k[-2:]]
  s=snippet.replace('def H2 :','def H'+str(i)+' :').replace('  joined 4 4 ∨ joined 5 3','  (g 0 1 2 = '+a+' ∧ g 13 14 15 = '+b+') →\n  joined 4 4 ∨ joined 5 3')
  blocks.append(s)
 s='import OMAReductions.R_'+PARENT.rsplit('.',1)[0].replace('.','_')+'\nimport Mathlib.Data.Finset.Card\nimport Mathlib.Order.Fin.Basic\n\nnamespace '+NS+'\n\n'+'\n\n'.join(blocks)+'\n\n'
 s+='theorem main : H1 → H2 → H3 → H4 → '+PRE+'.H2 := by\n  intro h1 h2 h3 h4 g\n  dsimp only\n  intro packet no5 yes5 no6 base outside\n  cases hl : g 0 1 2 <;> cases hr : g 13 14 15\n'
 for i in range(1,5):s+=f'  · exact h{i} g packet no5 yes5 no6 base outside ⟨hl,hr⟩\n'
 s+='\nend '+NS+'\n';p=OUT/'reductions'/(R+'.lean');p.parent.mkdir(exist_ok=True);p.write_text(s)
 return p

def rows(key):
 units,vs,r,raw=scenario(key);p=OUT/(key+'.lrat.gz');audit=json.loads((OUT/(key+'-cert.json')).read_text());assert audit['cnf_sha256']==hashlib.sha256(raw).hexdigest() and hashlib.sha256(p.read_bytes()).hexdigest()==audit['gzip_sha256']
 db={i:c for i,(_,c) in enumerate(r,1)};st=[];inp=set();digest=hashlib.sha256();last=len(r)
 with gzip.open(p,'rb') as h:
  for l in h:
   digest.update(l);a=list(map(int,l.split()));z=a.index(0,1);i=a[0];claim=tuple(a[1:z]);rs=tuple(a[z+1:-1]);assert i>last and a[-1]==0 and all(0<j<i for j in rs);assert replay(claim,rs,db)==rs;db[i]=claim;inp.update(j for j in rs if j<=len(r));st.append((i,rs));last=i
 assert not db[last] and digest.hexdigest()==audit['ascii_sha256'];order=sorted(inp)+[i for i,_ in st];index={i:j for j,i in enumerate(order)};used=sorted({abs(x) for i in order for x in db[i]});dense={v:j for j,v in enumerate(used)}
 atoms=[(4096 if k=='auxiliary' else 0)+256*a+16*b+c for k,a,b,c in [vs[i-1] for i in used]]
 return units,atoms,[[2*dense[abs(x)]+int(x>0) for x in db[i]] for i in order],[[index[k] for k in h] for _,h in st]

def clean(s):return '\n'.join(l for l in s.splitlines() if not l.startswith(('import ','#print ')))+'\n'
def assemble(key):
 idx=KEYS.index(key)+1;units,atoms,db,rs=rows(key);official.input_rows=lambda _: (units,atoms,db,rs);mods=official.generate(2,OUT,return_sources=True);base='W386Case2Geometry'
 bridge=(CERT/'RegisteredBridge.lean').read_text();fragment=bridge[bridge.index('namespace W386Bridge'):bridge.index('theorem forParent')]+'end W386Bridge\n'
 leaf='''theorem OMA.solution : '''+NS+'.H'+str(idx)+''' := by
  intro g
  dsimp only
  intro hp no5 _ no6 base outer endpoints
  obtain ⟨h0,h1⟩ := base
  obtain ⟨h2,h3,h4,h5⟩ := outer
  obtain ⟨h6,h7⟩ := endpoints
  apply W386Bridge.resultOfOutcome hp no5 no6
  apply W386Case2Geometry.finiteOutcome g hp
  intro u hu
  simp only [W386Case2Geometry.units,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
'''
 parts=[(N/'FiniteRules.lean').read_text(),mods['Case2Data'],mods['Case2Numeric'],mods['Case2Geometry'],mods['Case2Semantics'],fragment,leaf]
 prefix='import OMAReductions.R_'+R.replace('.','_')+'\nimport Mathlib\n\n';text=prefix+'\n'.join(map(clean,parts));p=OUT/'baseline'/'proofs'/(R+'.H'+str(idx)+'.lean');p.parent.mkdir(parents=True,exist_ok=True);p.write_text(text);rec={'key':key,'source_path':str(p.relative_to(OUT)),'source_bytes':len(text.encode()),'sha256':hashlib.sha256(text.encode()).hexdigest(),'reverified_inputs':len(db)-len(rs),'reverified_derived':len(rs),'trace_check':'strict-positive order and fresh complete structural replay','physical_parts':[len(clean(a).encode()) for a in parts]};(OUT/(key+'-baseline.json')).write_text(json.dumps(rec,indent=2)+'\n');print(rec,flush=True)
if __name__=='__main__':
 p=reduction()
 for key in sys.argv[1:]:assemble(key)

