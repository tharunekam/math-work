#!/usr/bin/env python3
"""Focused data/control checks; no Lean execution or source generation."""
import copy, hashlib, importlib.util, json, re, subprocess, tempfile
from pathlib import Path
import yaml

ROOT=Path(__file__).resolve().parents[1]
REPO=ROOT.parents[1]/'e1052-worktree'
CLAIM='733a8feb231069906739533002955426888c8450'
SCOPE='h3_ordinary14653_row764_segmented_026b'
SESSION='sess-20261214-0607-026b'
checks=[]

def record(name,ok):
    assert ok,name
    checks.append({'name':name,'passed':True})

def load(name,relative):
    spec=importlib.util.spec_from_file_location(name,ROOT/relative)
    module=importlib.util.module_from_spec(spec);spec.loader.exec_module(module)
    return module

inventory=json.loads((ROOT/'preparation/inventory.json').read_text())
for row in inventory['files']:
    b=(ROOT/row['path']).read_bytes()
    record('exact inventory '+row['path'],len(b)==row['bytes'] and hashlib.sha256(b).hexdigest()==row['sha256'])
    if row['path'].endswith('.py'):
        compile(b,row['path'],'exec');record('Python syntax '+row['path'],True)
for rel in inventory['preserved_paths_byte_identical']:
    original=subprocess.check_output(['git','show',inventory['baseline']+':verification/erdos1052/session-026b/row759/'+rel],cwd=REPO)
    record('immutable accepted bytes '+rel,original==(ROOT/rel).read_bytes())

producer=load('row764_generate','harness/generate.py')
reader=load('row764_auth','authentication/authenticate.py')
publisher=load('row764_publish','harness/publish_owned.py')
binding=json.loads((ROOT/'generation/input-binding.json').read_text())
record('original cutoff51/search53 independently retained',binding['exact_row']['cutoff_exponent']==51 and binding['exact_row']['exponent']==53)
word=producer.PACKED>>7;digits=[]
while word:
    if word&1:digits.append(8);word>>=1
    else:digits.append(1 if word&2 else 0);word>>=2
code=0
for digit in reversed(digits):code=digit+9*code
record('independent1119 instruction expansion/counts',len(digits)==1119 and {str(k):digits.count(k) for k in (0,1,8)}=={'0':78,'1':369,'8':672})

def shape(n):
    # Synthetic values test schema/termination rejection only. They are never
    # emitted as source, proved, or represented as real frontier transitions.
    trace={'schema_version':1,'session_id':SESSION,'row':764,'w':14653,'e':53,'mode':'ordinary','position':440,
      'packed':producer.PACKED,'cutoff':2**51,'encoded_actions':1119,'chunk_fuel':32,'max_segments':64,
      'segments':n,'fully_terminated':True,'cursors':[]}
    for i in range(n+1):
        pending=[] if i==n else [[55,{'lower':2048,'tags':[31,223,607],'ratio':[1,1]}]]
        trace['cursors'].append([pending,code//9**min(32*i,1119)])
    return trace

for validator_name,validator in [('orchestrator',producer.cursor_data),('independent reader',reader.cursor_data)]:
    for n in (35,36):
        data=shape(n);record(validator_name+' accepts only the synthetic complete data shape N'+str(n),validator(json.dumps(data).encode())==data)
    variants=[]
    d=shape(35);d['cursors'][-1][0]=[[55,None]];variants.append(('code0 with pending frontier',d))
    d=shape(35);d['cutoff']=2**53;variants.append(('wrong old cutoff',d))
    d=shape(35);d['row']=759;variants.append(('wrong row identity',d))
    d=shape(35);d['segments']=34;variants.append(('below original encoded lower bound',d))
    d=shape(35);d['cursors'][5][0]=[];variants.append(('early empty frontier',d))
    d=shape(35);d['cursors'][4][1]+=1;variants.append(('altered instruction suffix',d))
    for name,d in variants:
        try:validator(json.dumps(d).encode())
        except (RuntimeError,AssertionError):record(validator_name+' rejects '+name,True)
        else:raise AssertionError(validator_name+' accepted '+name)

LEDGER_REF='ce646eef09a61da4dff9f173a2187750707fad4e'
ledger=subprocess.check_output(['git','show',LEDGER_REF+':SWARM_STATE.md'],cwd=REPO,text=True)
claim=json.loads(subprocess.check_output(['git','show',CLAIM+':verification/erdos1052/session-026b/row764/claim.json'],cwd=REPO))
record('actual claim JSON exact scope/session',claim['scope']==SCOPE and claim['session_id']==SESSION and claim['status']=='CLAIMED')
scenarios=[('actual complete repaired claim ledger',ledger,True),
 ('later plain row764 OPEN',ledger+'\nrow764: OPEN\n',False),
 ('later plain row764 foreign claim',ledger+'\nrow764: CLAIMED(sess-foreign, 2026-12-14T11:00:00Z)\n',False),
 ('later exact PROVED_RELEASED',ledger+'\nPROVED_RELEASED('+SESSION+', 2026-12-14T11:00:00Z) — '+SCOPE+'\n',False),
 ('later foreign exact scope',ledger+'\nCLAIMED(sess-foreign, 2026-12-14T11:00:00Z) — '+SCOPE+'\n',False),
 ('unrelated previous row759 OPEN',ledger+'\nrow759: OPEN\n',True),
 ('incidental OPEN prose',ledger+'\nThe root is OPEN; '+SCOPE+' remains a separate reviewed task.\n',True),
 ('exact scope suffix cannot reauthorize',ledger+'\nrow764: OPEN\nCLAIMED('+SESSION+', 2026-12-14T11:00:00Z) — '+SCOPE+'_other\n',False)]
with tempfile.TemporaryDirectory(dir=ROOT/'preparation') as td:
    p=Path(td)
    for name,text,expected in scenarios:
        (p/'SWARM_STATE.md').write_text(text)
        try:publisher.assert_current_claim(p);accepted=True
        except RuntimeError:accepted=False
        record('ownership '+name,accepted==expected)

workflow=(ROOT/'harness/prepared-workflow.yml').read_text()
document=yaml.load(workflow,Loader=yaml.BaseLoader)
record('workflow branch and exact active row scope',document['on']['push']['branches']==['swarm/problem-Erdos1052.erdos_1052'] and document['on']['push']['paths'][0]=='.github/workflows/e1052-row764-026b.yml' and set(document['jobs'])=={'row764'})
for i,step in enumerate(document['jobs']['row764']['steps']):
    if 'run' in step:
        command=re.sub(r'\$\{\{.*?\}\}','FROZEN_EXPRESSION',step['run'])
        done=subprocess.run(['bash','-n'],input=command,text=True,capture_output=True)
        record('workflow Bash syntax step'+str(i),done.returncode==0)
record('strict resource ceilings unchanged','--memory-mib 3500 --compile-seconds 300 --kernel-seconds 300' in workflow)
record('canonical final outcome mandatory','CANONICAL_OUTCOME"] == "success"' in workflow and 'EVIDENCE_OUTCOME"] == "success"' in workflow)
record('native verifier fixed d682b25a',hashlib.sha256((ROOT/'harness/verify.py').read_bytes()).hexdigest()=='d682b25a76b18663b2508a4cb075140beb35c8e5d0fb87ce702e6252a02ed044')

report={'status':'FOCUSED_ROW764_PREPARATION_CHECKS_PASS','scope':SCOPE,'claim_commit':CLAIM,'actual_ledger_commit':LEDGER_REF,'checks':checks,'count':len(checks),
 'inventory_sha256':hashlib.sha256((ROOT/'preparation/inventory.json').read_bytes()).hexdigest(),
 'actual_lean_execution':False,'generated_proof_sources':False,'synthetic_traces_are_schema_only':True,'proof_accepted':False}
(ROOT/'preparation/focused-checks.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({'status':report['status'],'checks':len(checks),'proof_accepted':False}))
