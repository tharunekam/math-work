"""Run the stock compiler, replay each module, and record outputs, source and object hashes."""
import hashlib,json,os,sys,subprocess,time
from pathlib import Path
b=Path(__file__).resolve().parent
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def command(argv):
 t=time.monotonic()
 p=subprocess.run(argv,cwd=b,env={**os.environ,'LEAN_PATH':str(b),'LEAN_NUM_THREADS':'1'},stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
 return {'argv':argv,'exit':p.returncode,'output':p.stdout,'seconds':round(time.monotonic()-t,3)}
version=command(['lean','--version'])
modules=['ResidualNumeralRules','ResidualNumeralRows1','ResidualNumeralRows2','ResidualNumeralRows3','ResidualNumeralWindow','ResidualNumeralAudit']
receipt=dict(session='sess-20261209-0448-fc75c0',problem='Erdos1052',claim_commit='70cf676',inputs={'standalone_single_witnesses_sha256':'912876a975f6c20c3169ad4059399081cb3e1be4952ce61c826d46c86bf776e7','single_lucas_tree_sha256':'af4fa1f70f20332ad8cb7a6efbf15e44676872659ce4b26f8e4fae88d13e1a35'},coverage={'pure_indices':137,'mixed_indices':1,'square_indices':1,'trial_division_blocks':31,'eligible_residues_scanned':496}, version=version,arithmetic_input_sha256=sha(b/'rows.json'),modules=[])
def save(): (b/'check.json').write_text(json.dumps(receipt,indent=2)+'\n')
for m in modules:
 source=b/(m+'.lean')
 comp=command(['lean','-j1','-DElab.async=false','-DwarningAsError=true','-o',m+'.olean',source.name])
 row=dict(module=m,source_sha256=sha(source),compiler=comp)
 receipt['modules'].append(row);save()
 print(m,comp['exit'],comp['seconds'],comp['output'][:700],flush=True)
 if comp['exit']:sys.exit(comp['exit'])
 row['olean_sha256']=sha(b/(m+'.olean'))
 row['kernel']=command(['leanchecker','--verbose',m]);save()
 print('replay',m,row['kernel'],flush=True)
 if row['kernel']['exit']:sys.exit(row['kernel']['exit'])

audit=receipt['modules'][-1]['compiler']['output'].splitlines()
assert len(audit)==139
for line in audit:
 assert 'does not depend on any axioms' in line or set(line.split('[')[1].split(']')[0].split(', ')) <= {'propext','Quot.sound','Classical.choice'}
receipt['all_row_axiom_audits']=len(audit)
receipt['all_passed']=True
save()
