#!/usr/bin/env python3
"""Bind every preserved local proof attempt and exact original source."""
import hashlib
import json
from pathlib import Path

root = Path(__file__).resolve().parent
workspace = root.parent.parent
dest = 'verification/erdos1052/session-b3e8/compact-block-row706'
files = []
seen = set()
def add(relative, path):
    data = path.read_bytes()
    text = data.decode('utf-8')
    assert relative not in seen
    seen.add(relative)
    files.append({'path':dest+'/'+relative,'bytes':len(data),'sha256':hashlib.sha256(data).hexdigest(),
      'git_blob':hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest(),'content':text})
for attempt in ['attempt-01','attempt-02','attempt-03-finish','attempt-04-finish']:
    directory = root/attempt
    for p in sorted(directory.rglob('*')):
        if p.is_file():
            add(str(p.relative_to(root)),p)
    commands = json.loads((directory/'commands.json').read_text())
    for e in commands:
        for stream in ['stdout','stderr','resources']:
            entry = e[stream]
            b = (directory/entry['path']).read_bytes()
            assert len(b)==entry['bytes'] and hashlib.sha256(b).hexdigest()==entry['sha256']
for p in sorted((root/'project-02').rglob('*.lean')):
    add('accepted-source/'+str(p.relative_to(root/'project-02')),p)
for name in ['run_experiment.py','run_attempt02.py','prepare_finish.py','run_finish.py','run_finish04.py','prepare_packet.py','budget.json']:
    add('reproducers/'+name,root/name)
original = workspace/'h3-work/rows706-708-b3e8/actual/row706/proof/lemmas/E1052SessionB3e8/Row706'
for name in [f'Segment{i:02d}.lean' for i in range(27)]+['Final.lean']:
    add('original-row706/'+name,original/name)
recorder = workspace/'math-work/verification/erdos1052/session-b3e8/row688/verify.py'
add('inputs/accepted-recorder.py',recorder)
core = workspace/'h3-inputs/PureNumericDefault.lean'
assert hashlib.sha256(core.read_bytes()).hexdigest()=='a79cd8ce002cbd6c952e536a0fa31ebb0be92ad586ae40a4ac2811f1bc4e3e1c'
bindings = []
for directory in [root/'project',root/'project-02']:
    for p in sorted(directory.rglob('*.olean')):
        b=p.read_bytes()
        bindings.append({'path':str(p.relative_to(root)),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()})
status = {'schema':'e1052-compact-row706-block-local-milestone-v1',
  'session_id':'sess-20261214-0606-b3e8',
  'status':'EXACT27_SEGMENT_BLOCK_AND_ORIGINAL_ROW_CONTRACTS_KERNEL_VERIFIED',
  'accepted_attempts':['attempt-02','attempt-04-finish'],
  'preserved_rejected_attempts':['attempt-01','attempt-03-finish'],
  'source_and_stream_hashes_reconciled':True,
  'accepted_strict_compiles':6,'accepted_independent_kernel_replays':6,
  'all27_original_segment_checks_retained':True,
  'independent_original_literal_contracts':['position','accepted','closed'],
  'preverified_unchanged_core':{'source_git_blob':'900aa63f3c5c4f730f6bd0cf57e7bcab624fd965',
      'source_sha256':hashlib.sha256(core.read_bytes()).hexdigest(),
      'native_sha256':'17d6165e17493bfb30a5eff642ed152c886213d6f3b9c8b9f805c6779833f9b9',
      'actual_original_row706_run':49243525594,'actual_original_commit':'77ea723ef5d737cd4e48dcd518d3c2649f85d307'},
  'native_object_bindings':bindings,
  'budget':json.loads((root/'budget.json').read_text()),
  'no_new_row_closure':True,'row706_already_proved':True,'full_H3_proof':False,'stock_verdict':None}
(root/'milestone.json').write_text(json.dumps(status,indent=2)+'\n')
add('milestone.json',root/'milestone.json')
(root/'upload-payload.json').write_text(json.dumps(files,separators=(',',':')))
index={k:v for k,v in status.items() if k!='native_object_bindings'}
index['files']=[{k:v for k,v in f.items() if k!='content'} for f in files]
index['tree_entries']=[{'path':f['path'],'mode':'100644','type':'blob','sha':f['git_blob']} for f in files]
index['tree_entries'].append({'path':dest+'/inputs/PureNumericDefault.lean','mode':'100644','type':'blob','sha':'900aa63f3c5c4f730f6bd0cf57e7bcab624fd965'})
(root/'packet-index.json').write_text(json.dumps(index,indent=2)+'\n')
print(json.dumps({'files':len(files),'payload_bytes':(root/'upload-payload.json').stat().st_size,
    'tree_entries':len(index['tree_entries']),'status':status['status']}))
