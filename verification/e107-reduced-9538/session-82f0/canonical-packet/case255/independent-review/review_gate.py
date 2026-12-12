"""Independently review the concrete Case255 expansion for sess-20261211-2255-82f0.

This only compares source/control bytes and checks shell syntax. No proof,
workflow, generator, original file, or Git reference is changed or executed.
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
ROOT=REPO/'verification/e107-reduced-9538/session-82f0/canonical-packet/case255'
GATE=ROOT/'gate'; OUT=ROOT/'independent-review'
OLD=REPO/'verification/e107-reduced-9538/session-82f0/canonical-interface/gate'
SESSION='sess-20261211-2255-82f0'
CLAIM='93bae7564d89d4fcd2f2977207dbe070b4e219d4'
PINS={
    'check.py':'e9bea0a07764780b85854a32551d74aed32fd4b46ad42f35c4a94c93656931e6',
    'request.json':'ab75bda134a7c84eadb2f94734573efd190ff629e23cea8e2875e14f83810316',
    'e107-packet-case255-82f0.yml':'4d7969dca631e29cb9a7fae72fe04e98136dfff6440a4762fa2f2b2e66156957',
    'staging-manifest.json':'8645bcdaa920c21b0c24ca56d87df0364902ca4b0505e2322a1791c264dbb5db',
}
DRIVER_CHANGES=[
    ('Check the genuine E107 root -> child -> leaf interface with unchanged stock tools.','Check the genuine E107 root -> quadrant -> intermediate -> case255 leaf with unchanged stock tools.',1),
    ('The three local prerequisites are introduced sequentially.','The four source stages are introduced sequentially.',1),
    ('e107-canonical-stock-native-receipt-v1','e107-case255-stock-native-receipt-v1',1),
    ('e107-canonical-stock-native-v1','e107-case255-stock-native-v1',1),
    ('["root", "child", "leaf"]','["root", "quadrant", "intermediate", "leaf"]',2),
    ('["reduction", "reduction", "step"]','["reduction", "reduction", "reduction", "step"]',1),
    ('Wrong root/child/leaf kinds','Wrong root/quadrant/intermediate/leaf kinds',1),
    ('len(audit["axiom_names"]) == 7','len(audit["axiom_names"]) == 8',1),
    ('len(set(audit["axiom_names"])) == 7','len(set(audit["axiom_names"])) == 8',1),
    ('len(audit["examples"]) == 3','len(audit["examples"]) == 4',1),
    ('stages[2]["module"]','stages[3]["module"]',2),
    ('Exact canonical root, real child, and sample-21 leaf contracts.','Exact canonical root, quadrant, intermediate, and case255 leaf contracts.',1),
    ('len(summary["native"]) == 4','len(summary["native"]) == 5',1),
    ('Exact root reduction, real child reduction and sample-21 leaf accepted locally by unchanged stock checker and separate strict compiler/kernel gates','Exact Case255 root/quadrant/intermediate reductions and singleton leaf accepted locally by unchanged stock checker and separate strict compiler/kernel gates; other range premises remain explicit',1),
    ('"native_modules": 4, "public_axiom_reports": 7','"native_modules": 5, "public_axiom_reports": 8',1),
]
WORKFLOW_CHANGES=[
    ('E107 genuine canonical interface and real child 82f0','E107 Case255 genuine canonical four-stage chain 82f0',1),
    ('verification/e107-reduced-9538/session-82f0/canonical-interface/gate','verification/e107-reduced-9538/session-82f0/canonical-packet/case255/gate',5),
    ('e107-canonical-82f0','e107-packet-case255-82f0',9),
    ("      - 'lemmas/E107Session82f0/Prototype/Root.lean'\n      - 'lemmas/E107Session82f0/Prototype/Child.lean'\n      - 'lemmas/E107Session82f0/Prototype/Leaf.lean'", "      - 'lemmas/E107Session82f0/Prototype/Root.lean'\n      - 'lemmas/E107Session82f0/PacketSmoke/Case255/Quadrant.lean'\n      - 'lemmas/E107Session82f0/PacketSmoke/Case255/Intermediate.lean'\n      - 'lemmas/E107Session82f0/PacketSmoke/Case255/Leaf.lean'",1),
    ('            /lemmas/E107Session82f0/Prototype/','            /lemmas/E107Session82f0/Prototype/Root.lean\n            /lemmas/E107Session82f0/PacketSmoke/Case255/',1),
    ('name: canonical-stock-and-native','name: case255-stock-and-native',1),
    ('Check real root child and leaf with both gates','Check the exact Case255 chain with both gates',1),
]

def fp(b):
    return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),
            'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def row(p):return {'path':str(p.relative_to(REPO)),**fp(p.read_bytes())}
def inverse_compare(old,new,changes):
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

for n,h in PINS.items():assert fp((GATE/n).read_bytes())['sha256']==h
manifest=json.loads((GATE/'staging-manifest.json').read_bytes())
assert manifest['session']==SESSION and len(manifest['files'])==11
for x in manifest['files']:assert fp((REPO/x['path']).read_bytes())=={k:x[k] for k in ('bytes','sha256','git_blob')}
old_driver=(OLD/'check.py').read_bytes();new_driver=(GATE/'check.py').read_bytes()
assert fp(old_driver)['sha256']=='3351f5ba51b6b7b2e8c971f8f57578eafc78c96c2b10a51362ea026a34911747'
inverse_compare(old_driver,new_driver,DRIVER_CHANGES)
trees=[ast.parse(b) for b in (old_driver,new_driver)]
helpers=[]
for source,tree in zip((old_driver,new_driver),trees):
    helpers.append({n.name:ast.get_source_segment(source.decode(),n) for n in ast.walk(tree)
                    if isinstance(n,(ast.FunctionDef,ast.AsyncFunctionDef)) and n.name!='main'})
assert helpers[0]==helpers[1] and len(helpers[0])==16
need_sites=[sum(isinstance(n,ast.Call) and isinstance(n.func,ast.Name) and n.func.id=='need' for n in ast.walk(t)) for t in trees]
assert need_sites[0]==need_sites[1]
old_workflow=(OLD/'e107-canonical-82f0.yml').read_bytes()
new_workflow=(GATE/'e107-packet-case255-82f0.yml').read_bytes()
assert fp(old_workflow)['sha256']=='9d25854dd756b4c6aeb7b5c29bbe9aadd9784af45fab3bd257967a28eb992295'
inverse_compare(old_workflow,new_workflow,WORKFLOW_CHANGES)
workflow=yaml.load(new_workflow,Loader=yaml.BaseLoader)
assert workflow['permissions']=={'contents':'read'} and len(workflow['jobs'])==1
job=workflow['jobs']['canonical'];assert job['timeout-minutes']=='335' and job['runs-on']=='ubuntu-24.04'
shell=[s['run'] for s in job['steps'] if 'run' in s]
for text in shell:
    p=subprocess.run(['bash','-n'],input=text.encode(),capture_output=True)
    assert p.returncode==0 and not p.stderr

old=json.loads((OLD/'request.json').read_bytes());new=json.loads((GATE/'request.json').read_bytes())
assert new['schema']=='e107-case255-stock-native-v1' and new['claim_commit']==CLAIM
assert new['workflow_path']=='.github/workflows/e107-packet-case255-82f0.yml'
for k in ('enabled','session','upstream','runtime','canonical','execution'):assert new[k]==old[k],k
assert len(new['canonical'])==6 and len(new['upstream']['trusted_files'])==98
assert new['stages'][0]==old['stages'][0]
assert [x['id'] for x in new['stages']]==['root','quadrant','intermediate','leaf']
assert [x['hypothesis_count'] for x in new['stages']]==[4,2,3,0]
assert [x['expected']['type'] for x in new['stages']]==['reduction','reduction','reduction','step']
claim=json.loads((ROOT/'claim.json').read_bytes())
assert claim['session_id']==SESSION
repair=json.loads((ROOT/'source-repair/repair.json').read_bytes())
repairs={x['id']:x for x in repair['source_rows']}
for stage,c in zip(new['stages'][1:],claim['lemma_rows']):
    b=(REPO/stage['source_path']).read_bytes();rr=repairs[c['id']]
    assert stage['source_path']==c['owned_copy']==rr['source_path']
    assert fp(b)==rr['repaired']=={k:stage[k] for k in ('bytes','sha256','git_blob')}
    assert stage['path']==c['path'] and stage['imports']==c['imports']
    assert stage['expected']['target']==c['target'] and stage['expected']['theorem']==c['theorem']
    assert stage['expected']['problem']==c['path'].split('/',1)[1][:-5]
    assert stage['expected']['imports']==c['imports'][0]
    assert stage['expected']['verdict']=='accepted'
    assert stage['expected']['reason']=='kernel accepted; axioms within propext, Classical.choice, Quot.sound'
    assert re.findall(rb'^import ([A-Za-z0-9_.]+)\s*$',b,re.M)==[i.encode() for i in stage['imports']]
    if c['kind']=='reduction':
        assert stage['module']==c['module']==stage['expected']['module']
        ns=c['theorem'].removesuffix('.main')
        assert ('namespace '+ns).encode() in b
        local_type=' → '.join([f'H{i}' for i in range(1,c['hypothesis_count']+1)]+[c['target']])
        assert ('theorem main : '+local_type+' := by').encode() in b
    else:
        assert stage['module']=='E107Case255Leaf82f0' and 'module' not in stage['expected']
        assert ('theorem OMA.solution : '+c['target']+' := by').encode() in b
for i,stage in enumerate(new['stages']):
    assert stage['imports']==[new['canonical'][-1]['module'] if i==0 else new['stages'][i-1]['module']]

expected_examples=[old['audit']['examples'][0]]
for c in claim['lemma_rows']:
    if c['kind']=='reduction':
        ns=c['theorem'].removesuffix('.main')
        typ=' → '.join([ns+f'.H{i}' for i in range(1,c['hypothesis_count']+1)]+[c['target']])
    else:typ=c['target']
    expected_examples.append({'type':typ,'term':c['theorem']})
expected_names=old['audit']['axiom_names'][:5]+[c['theorem'] for c in claim['lemma_rows']]
assert new['audit']=={'module':'E107Case255Audit82f0','examples':expected_examples,'axiom_names':expected_names}
assert len(set(expected_names))==8
assert len(new['audit']['examples'])==4
assert {k:new['provenance'][k] for k in old['provenance']}==old['provenance']
assert set(new['provenance'])-set(old['provenance'])=={'case255_chain'}
provenance=new['provenance']['case255_chain']
assert provenance['claim_commit']==CLAIM and provenance['root_source_read_only'] is True
assert provenance['closed_case_interval']==[255,256]
assert provenance['complete_990_scope_claimed'] is False and provenance['registered_H2_proved'] is False
assert provenance['publication_scope_claimed'] is False
audit_path=REPO/'verification/e107-reduced-9538/session-82f0/canonical-interface/stock-native-run-48938750033/independent-audit.json'
actual=json.loads(audit_path.read_bytes());assert actual['complete'] is True
assert fp(audit_path.read_bytes())['sha256']==provenance['prototype_acceptance']['audit_sha256']=='7e504b04b396b9bbd3531932cb7ef30bac3c10589d2f04cf5630dff0c0a2d477'
assert provenance['prototype_acceptance']=={'status':'AUTHENTICATED_PASS','audit_sha256':fp(audit_path.read_bytes())['sha256'],
    'stock_checks':3,'strict_compiler_fresh_kernel_pairs':4,'public_type_examples':3,'ordered_axiom_reports':7,'audit_assertions':1855}
restored=copy.deepcopy(new)
for k in ('schema','scope','claim_commit','workflow_path','stages','audit'):restored[k]=old[k]
del restored['provenance']['case255_chain'];assert restored==old
assert not (REPO/new['workflow_path']).exists(), 'Expected inactive reviewed draft'
report={'schema':'e107-case255-independent-gate-review-v1','session':SESSION,
    'observed_utc':datetime.now(timezone.utc).isoformat(),'status':'PASS_SOURCE_REVIEW_ONLY',
    'claim_commit':CLAIM,'reviewer':'/root/audit_upstream_prs',
    'manifest':row(GATE/'staging-manifest.json'),'controls':[row(GATE/n) for n in PINS if n!='staging-manifest.json'],
    'driver_substitution_categories':len(DRIVER_CHANGES),'driver_inverse_exact':True,
    'all_helpers_byte_identical':[{'name':n,'sha256':hashlib.sha256(s.encode()).hexdigest()} for n,s in sorted(helpers[0].items())],
    'static_need_sites_before_after':need_sites,'workflow_inverse_exact':True,
    'workflow_substitution_categories':len(WORKFLOW_CHANGES),'bash_syntax_blocks':len(shell),
    'request_inverse_exact_outside_declared_scope':True,
    'source_type_examples_independently_reconstructed':expected_examples,'ordered_names':expected_names,
    'actual_prototype_acceptance':row(audit_path),
    'required_counts':{'stock_stages':4,'strict_compiler_fresh_kernel_pairs':5,'raw_commands':14,
                       'public_type_examples':4,'ordered_named_axiom_reports':8,
                       'canonical_ancestors':6,'trusted_upstream_files':98},
    'preserved':'Same stock commands, runtime pins, historical upstream tools tree, strict flags, timeouts, diagnostics, fresh native build, source/object/sidecar invariants, named axiom provenance and always-upload behavior.',
    'scope':'Only the exact original Case255 chain; the non-case255 range hypotheses remain explicit.',
    'no_new_lean_execution':True,'no_new_workflow_run':True,'case255_accepted':False,
    'all_990_canonical_leaves_proved':False,'registered_H2_proved':False,'publication_performed':False}
(OUT/'gate-review.json').write_text(json.dumps(report,indent=2,sort_keys=True)+'\n')
staging={'session':SESSION,'status':'CASE255_INDEPENDENT_GATE_REVIEW_ONLY',
         'files':[row(Path(__file__).resolve()),row(OUT/'gate-review.json')]}
(OUT/'gate-review-staging.json').write_text(json.dumps(staging,indent=2,sort_keys=True)+'\n')
print(json.dumps({'review':row(OUT/'gate-review.json'),'manifest':row(OUT/'gate-review-staging.json')},sort_keys=True))
