"""Check invertibility and theorem targets of W138's five generated namespace wrappers."""
from pathlib import Path
import collections,hashlib,json,re,sys,tempfile
W=Path('../w138-split/whole').resolve();sys.path.insert(0,str(W))
import integrate_cases as integrator
H=lambda b:hashlib.sha256(b).hexdigest()
with tempfile.TemporaryDirectory() as scratch:
 root=Path(scratch);packet=root/'packet';packet.mkdir();base=W.parent/'clean'
 for name in ['proofs','reductions']:(packet/name).symlink_to(base/name)
 (packet/'manifest.json').symlink_to(W/'manifest.json')
 stage=root/'stage';receipt=root/'receipt';integrator.stage(base,packet,stage,receipt);rows={}
 for name,case in integrator.CASES.items():
  path=base/'proofs'/(case+'.lean');raw=path.read_bytes();s=(stage/(name+'.lean')).read_text()
  intro='namespace W138'+name+'\n\n';outro='\nend W138'+name+'\n\n#print axioms W138'+name+'.closed\n'
  assert s.count(intro)==1 and s.count(outro)==1 and s.count('theorem closed :')==1
  back=s.replace(intro,'',1).removesuffix(outro).replace('theorem closed :','theorem OMA.solution :',1);assert back.encode()==raw
  namespaces=re.findall(r'(?m)^namespace ([^\s]+)$',back);assert namespaces==re.findall(r'(?m)^end ([^\s]+)$',back)
  assert all(line.endswith(' in') for line in back.splitlines() if line.startswith('set_option '))
  assert not any(line.startswith(('attribute ','initialize ','syntax ','macro ','notation ','export ','scoped ','elab ','#','namespace _root_')) for line in back.splitlines())
  assert '_root_' not in back
  cases=[line for line in back.splitlines() if line.startswith('instance ')];assert len(cases)==1 and cases[0].startswith('instance instDecidableValid (units : List Unit) (r : Rule) : Decidable (Rule.Valid units r)')
  assert namespaces==['W93Sem','W40Coloring','W40Atoms','W40Rules','W93Rup','W93Proof','W93Geom','W93Geom','W138LeafBridge']
  assert ('theorem closed : '+integrator.target(case)+' := by') in s
  rows[name]={'original':H(raw),'reversed':H(back.encode()),'scoped':H(s.encode()),'registered_type':integrator.target(case)}
 final=(stage/'Complete.lean').read_text();order=integrator.ns(integrator.PRIMARY)+'.main W138CaseFF.closed\n    ('+integrator.ns(integrator.SECONDARY)+'.main W138CaseFTFalse.closed W138CaseFTTrue.closed)\n    W138CaseTF.closed W138CaseTT.closed'
 assert order in final;assert 'theorem W138Complete.solution : '+integrator.target(integrator.PARENT)+' :=' in final
 result={'supplemental_scope_review':'Byte-level and structural verification; no integrated kernel verdict is asserted here','generator_sha256':H((W/'integrate_cases.py').read_bytes()),'manifest_sha256':H((W/'manifest.json').read_bytes()),'authenticated_inputs':len(json.loads((W/'manifest.json').read_text())['inputs']),'cases':rows,'complete':H(final.encode()),'main':final,'required_axioms_gate':['propext','Classical.choice','Quot.sound']}
 Path('SCOPE_REVIEW.json').write_text(json.dumps(result,indent=2)+'\n');print('exact five original sources with reversible transformation; correct root assembly')
