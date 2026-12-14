#!/usr/bin/env python3
"""Durable source candidate and actually accepted input/init receipts."""
import hashlib
import json
from pathlib import Path
root=Path(__file__).resolve().parent
dest='verification/erdos1052/session-b3e8/compact-frontier-row841'
files=[]
def add(relative,path):
    data=path.read_bytes()
    files.append({'path':dest+'/'+relative,'bytes':len(data),'sha256':hashlib.sha256(data).hexdigest(),
       'git_blob':hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest(),
       'content':data.decode('utf-8')})
for name in ['generate.py','run.py','prepare_init_packet.py','source-manifest.json']:
    add(name,root/name)
for p in sorted((root/'project').rglob('*.lean')):
    add('candidate/'+str(p.relative_to(root/'project')),p)
for p in sorted((root/'init-01').rglob('*')):
    if p.is_file():add('init-01/'+str(p.relative_to(root/'init-01')),p)
commands=json.loads((root/'init-01/commands.json').read_text())
assert len(commands)==13 and all(c['status']=='passed' and c['exit_code']==0 for c in commands)
for c in commands:
    for stream in ('stdout','stderr','resources'):
        e=c[stream];b=(root/'init-01'/e['path']).read_bytes()
        assert len(b)==e['bytes'] and hashlib.sha256(b).hexdigest()==e['sha256']
manifest=json.loads((root/'source-manifest.json').read_text())
result=json.loads((root/'init-01/result.json').read_text())
assert len(result['axiom_reports'])==243
status={'schema':'e1052-row841-compact-source-and-input-milestone-v1',
    'session_id':'sess-20261214-0606-b3e8','status':'SOURCE_CANDIDATE_AND_EXACT_INPUT_GUARDS_KERNEL_VERIFIED',
    'accepted_compile_pairs':6,'accepted_commands':13,'raw_streams':39,'named_axiom_reports':243,
    'exact_original_path_identities':121,'exact_original_parameter_triples':120,'exact_original_cell':True,
    'generic_residual_composition_proved':True,
    'all120_finite_transition_blocks_pending':True,'full_compact_row841_contract_pending':True,
    'all120_original_transitions_and3837_actions_retained_in_source':True,
    'trailing_zero_opcodes_retained':4,'original_actual_row841_run':49235246875,
    'candidate_flattened_bytes_including_shared_helpers':manifest['candidate_flattened_bytes_including_unchanged_shared_helpers'],
    'candidate_source_budget_not_a_full_H3_solution':True,'new_row_closures_supplied':0,
    'full_H3_proof':False,'stock_verdict':None}
(root/'init-milestone.json').write_text(json.dumps(status,indent=2)+'\n')
add('init-milestone.json',root/'init-milestone.json')
(root/'init-upload-payload.json').write_text(json.dumps(files,separators=(',',':')))
index=({**status,'files':[{k:v for k,v in f.items() if k!='content'} for f in files],
  'tree_entries':[{'path':f['path'],'mode':'100644','type':'blob','sha':f['git_blob']} for f in files]})
(root/'init-packet-index.json').write_text(json.dumps(index,indent=2)+'\n')
print(json.dumps({'files':len(files),'unique_blobs':len({x['git_blob'] for x in files}),
    'payload_bytes':(root/'init-upload-payload.json').stat().st_size,'status':status['status']}))
