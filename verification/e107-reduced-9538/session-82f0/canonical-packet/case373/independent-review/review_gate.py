"""Independent inactive Case373 gate review, sess-20261211-2255-82f0.

Only review records are written. No source, gate, Git ref, workflow or Lean
execution is changed. Actual Case255 acceptance remains a launch prerequisite.
"""
from pathlib import Path
from datetime import datetime, timezone
import ast
import copy
import hashlib
import json
import re
import subprocess
import yaml

REPO=Path('/workspace/scratch/91ecf0fdc17d/proofscope-e107-82f0')
ROOT=REPO/'verification/e107-reduced-9538/session-82f0/canonical-packet/case373'
GATE=ROOT/'gate';OUT=ROOT/'independent-review'
BASE=REPO/'verification/e107-reduced-9538/session-82f0/canonical-packet/case255/gate'
SESSION='sess-20261211-2255-82f0';CLAIM='4ef5ed8f2cc297a157873d01b5d00059ccdeac55'
PINS={
    'check.py':'40d18071547cd1cf5dd71e2107dda8015dfd65e9f750f21d62ae901dd120003a',
    'request.json':'65309ae382eef5a95a51cda268aa56441247b023c744217fe795bea60a732795',
    'e107-packet-case373-82f0.yml':'84a72851bb8b2871153a729846e1bf68f495c1a5a3e2a6ae2ec903af0436bbc5',
    'staging-manifest.json':'86377fcc4ed0d63568e099d9f553b4bfea9af3c756334056f06477d844333f85',
}

def fp(b):
    return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),
            'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def record(p):return {'path':str(p.relative_to(REPO)),**fp(p.read_bytes())}
def exact_changes(old,new,changes):
    forward=old
    for a,b,n in changes:
        assert forward.count(a.encode())==n,a
        forward=forward.replace(a.encode(),b.encode())
    assert forward==new
    inverse=new
    for a,b,n in reversed(changes):
        assert inverse.count(b.encode())==n,b
        inverse=inverse.replace(b.encode(),a.encode())
    assert inverse==old

for name,sha in PINS.items():assert fp((GATE/name).read_bytes())['sha256']==sha
manifest=json.loads((GATE/'staging-manifest.json').read_bytes())
assert manifest['session']==SESSION and len(manifest['files'])==11
for x in manifest['files']:assert fp((REPO/x['path']).read_bytes())=={k:x[k] for k in ('bytes','sha256','git_blob')}
old_driver=(BASE/'check.py').read_bytes();new_driver=(GATE/'check.py').read_bytes()
assert fp(old_driver)['sha256']=='e9bea0a07764780b85854a32551d74aed32fd4b46ad42f35c4a94c93656931e6'
driver_changes=[('case255','case373',4),('Case255','Case373',1),('singleton leaf','three-case leaf',1)]
exact_changes(old_driver,new_driver,driver_changes)
trees=[ast.parse(x) for x in (old_driver,new_driver)]
helpers=[{n.name:ast.get_source_segment(b.decode(),n) for n in ast.walk(t)
          if isinstance(n,(ast.FunctionDef,ast.AsyncFunctionDef)) and n.name!='main'}
         for b,t in zip((old_driver,new_driver),trees)]
assert helpers[0]==helpers[1] and len(helpers[0])==16
need_sites=[sum(isinstance(n,ast.Call) and isinstance(n.func,ast.Name) and n.func.id=='need' for n in ast.walk(t)) for t in trees]
assert need_sites[0]==need_sites[1]
old_workflow=(BASE/'e107-packet-case255-82f0.yml').read_bytes()
new_workflow=(GATE/'e107-packet-case373-82f0.yml').read_bytes()
assert fp(old_workflow)['sha256']=='4d7969dca631e29cb9a7fae72fe04e98136dfff6440a4762fa2f2b2e66156957'
workflow_changes=[('case255','case373',15),('Case255','Case373',6)]
exact_changes(old_workflow,new_workflow,workflow_changes)
w=yaml.load(new_workflow,Loader=yaml.BaseLoader);assert w['permissions']=={'contents':'read'} and len(w['jobs'])==1
job=w['jobs']['canonical'];assert job['runs-on']=='ubuntu-24.04' and job['timeout-minutes']=='335'
shell=[s['run'] for s in job['steps'] if 'run' in s]
for s in shell:
    r=subprocess.run(['bash','-n'],input=s.encode(),capture_output=True);assert r.returncode==0 and not r.stderr

old=json.loads((BASE/'request.json').read_bytes());new=json.loads((GATE/'request.json').read_bytes())
assert new['schema']=='e107-case373-stock-native-v1' and new['claim_commit']==CLAIM
assert new['workflow_path']=='.github/workflows/e107-packet-case373-82f0.yml'
for k in ('enabled','session','upstream','runtime','canonical','execution'):assert old[k]==new[k],k
assert new['stages'][0]==old['stages'][0]
assert [x['id'] for x in new['stages']]==['root','quadrant','intermediate','leaf']
assert [x['hypothesis_count'] for x in new['stages']]==[4,4,3,0]
assert [x['expected']['type'] for x in new['stages']]==['reduction','reduction','reduction','step']
claim=json.loads((ROOT/'claim.json').read_bytes());assert claim['session_id']==SESSION
repair=json.loads((ROOT/'source-repair/repair.json').read_bytes());repairs={x['id']:x for x in repair['source_rows']}
for stage,c in zip(new['stages'][1:],claim['lemma_rows']):
    b=(REPO/stage['source_path']).read_bytes()
    assert stage['source_path']==c['owned_copy']==repairs[c['id']]['source_path']
    assert fp(b)==repairs[c['id']]['repaired']=={k:stage[k] for k in ('bytes','sha256','git_blob')}
    assert stage['path']==c['path'] and stage['imports']==c['imports']
    assert stage['hypothesis_count']==c['hypothesis_count']
    assert stage['expected']['target']==c['target'] and stage['expected']['theorem']==c['theorem']
    assert stage['expected']['problem']==c['path'].split('/',1)[1][:-5]
    assert stage['expected']['imports']==c['imports'][0] and stage['expected']['verdict']=='accepted'
    assert stage['expected']['reason']=='kernel accepted; axioms within propext, Classical.choice, Quot.sound'
    assert re.findall(rb'^import ([A-Za-z0-9_.]+)\s*$',b,re.M)==[i.encode() for i in stage['imports']]
    if c['kind']=='reduction':
        assert stage['module']==c['module']==stage['expected']['module']
        ns=c['theorem'].removesuffix('.main');assert ('namespace '+ns).encode() in b
        typ=' → '.join([f'H{i}' for i in range(1,c['hypothesis_count']+1)]+[c['target']])
        assert ('theorem main : '+typ+' := by').encode() in b
    else:
        assert stage['module']=='E107Case373Leaf82f0' and 'module' not in stage['expected']
        assert ('theorem OMA.solution : '+c['target']+' := by').encode() in b
for i,stage in enumerate(new['stages']):
    assert stage['imports']==[new['canonical'][-1]['module'] if i==0 else new['stages'][i-1]['module']]
examples=[old['audit']['examples'][0]]
for c in claim['lemma_rows']:
    ns=c['theorem'].removesuffix('.main')
    typ=' → '.join([ns+f'.H{i}' for i in range(1,c['hypothesis_count']+1)]+[c['target']]) if c['kind']=='reduction' else c['target']
    examples.append({'type':typ,'term':c['theorem']})
names=old['audit']['axiom_names'][:5]+[c['theorem'] for c in claim['lemma_rows']]
assert new['audit']=={'module':'E107Case373Audit82f0','examples':examples,'axiom_names':names}
assert len(set(names))==8 and len(examples)==4
assert {k:new['provenance'][k] for k in old['provenance']}==old['provenance']
assert set(new['provenance'])-set(old['provenance'])=={'case373_chain'}
extra=new['provenance']['case373_chain']
assert extra['claim_commit']==CLAIM and extra['root_source_read_only'] is True
assert extra['case255_run']==48941261611 and extra['case255_worker']=='e18f03d7f0dd441784fff76e864e0a0c4126fc1f'
assert extra['case255_gates_must_be_authenticated_before_activation'] is True
assert extra['case255_acceptance_claimed_by_this_request'] is False
assert extra['closed_case_interval']==[373,376] and extra['closed_case_indices']==[373,374,375]
assert extra['complete_990_scope_claimed'] is False and extra['registered_H2_proved'] is False
assert extra['publication_scope_claimed'] is False
leaf=(REPO/new['stages'][3]['source_path']).read_text()
blocks=re.findall(r'private def block\d+_\d+ : List Nat := \[(.*?)\]',leaf,re.S)
inventory={'trace_extend':leaf.count('.trace_extend '),'trace_finalize':leaf.count('.trace_finalize '),
           'decide_kernel_goals':leaf.count('by decide +kernel'),
           'trace_words':sum(len(re.findall(r'0x[0-9a-fA-F]+',x)) for x in blocks),
           'packed_table_chunks':len(re.findall(r'if j = \d+ then',leaf))}
assert inventory==extra['source_trace_inventory']
restored=copy.deepcopy(new)
for k in ('schema','scope','claim_commit','workflow_path','stages','audit'):restored[k]=old[k]
del restored['provenance']['case373_chain'];assert restored==old
assert not (REPO/new['workflow_path']).exists()
report={'schema':'e107-case373-independent-gate-review-v1','session':SESSION,
    'observed_utc':datetime.now(timezone.utc).isoformat(),'status':'PASS_INACTIVE_SOURCE_REVIEW_ONLY',
    'claim_commit':CLAIM,'reviewer':'/root/audit_upstream_prs','manifest':record(GATE/'staging-manifest.json'),
    'controls':[record(GATE/n) for n in PINS if n!='staging-manifest.json'],
    'driver_changes':[{'old':a,'new':b,'occurrences':n} for a,b,n in driver_changes],
    'workflow_changes':[{'old':a,'new':b,'occurrences':n} for a,b,n in workflow_changes],
    'exact_driver_and_workflow_inverses':True,
    'identical_helpers':[{'name':n,'sha256':hashlib.sha256(s.encode()).hexdigest()} for n,s in sorted(helpers[0].items())],
    'static_need_sites_before_after':need_sites,'bash_syntax_blocks':len(shell),
    'request_inverse_exact_outside_declared_scope':True,'independent_examples':examples,'ordered_names':names,
    'required_counts':{'stock_stages':4,'strict_compiler_fresh_kernel_pairs':5,'raw_commands':14,
                       'public_type_examples':4,'ordered_named_axioms':8,'source_positioned_audit_messages':16,
                       'canonical_ancestors':6,'trusted_upstream_files':98},
    'source_trace_inventory':inventory,'retained_hypothesis_counts':[4,4,3,0],
    'scope':'Only leaf cases373,374,375; the two reductions retain all other range premises.',
    'activation_prerequisites':['Authenticated complete Case255 run48941261611 PASS','Coordinator immutable source/control readback and authorized single activation'],
    'case255_acceptance_claimed':False,'case373_acceptance_claimed':False,'activation_authorized_by_this_report':False,
    'new_lean_execution':False,'new_workflow_run':False,'all_990_canonical_leaves_proved':False,
    'registered_H2_proved':False,'publication_performed':False}
(OUT/'gate-review.json').write_text(json.dumps(report,indent=2,sort_keys=True)+'\n')
staging={'session':SESSION,'status':'CASE373_INDEPENDENT_INACTIVE_GATE_REVIEW_ONLY',
         'files':[record(Path(__file__).resolve()),record(OUT/'gate-review.json')]}
(OUT/'gate-review-staging.json').write_text(json.dumps(staging,indent=2,sort_keys=True)+'\n')
print(json.dumps({'review':record(OUT/'gate-review.json'),'manifest':record(OUT/'gate-review-staging.json')},sort_keys=True))
