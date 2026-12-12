#!/usr/bin/env python3
"""Freeze a guard-only GPath retry. SESSION_ID: sess-20261211-2255-82f0."""
from pathlib import Path
import copy
import datetime
import hashlib
import json
import subprocess

R = Path('/workspace/scratch/91ecf0fdc17d/proofscope-82f0')
D = Path(__file__).resolve().parent
S = '7e89c2cacb1c108177033bd7a75f654e7ec7ed4a'
A = 'bbc22938dd9bea054cab8d66506e3191511c291d'
P = 'verification/erdos128/session-82f0/gpath-support/'
H = P + 'harness/'
SESSION = 'sess-20261211-2255-82f0'
OLD = 'd383959fe0069df90ec35a3a384779907d44f92274578d79c2873e1d6db026f3'
NEW = '7daf359f47f596a28e26fd6418489be55824f8d37fd36972be93b9af0b78553f'

def bind(raw):
    return {'bytes': len(raw), 'sha256': hashlib.sha256(raw).hexdigest(),
            'git_blob': hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()}

def native(commit, path):
    return subprocess.check_output(['git', 'show', commit+':'+path], cwd=R)

def write(path, raw):
    path.parent.mkdir(parents=True, exist_ok=True)
    if path.exists():
        assert path.read_bytes() == raw, 'Refuse to replace immutable bytes: '+str(path)
    else:
        path.write_bytes(raw)
    return bind(raw)

def dump(path, value):
    return write(path, (json.dumps(value, sort_keys=True, indent=2)+'\n').encode())

old_request_path = H+'requests/gpath14-original-endpoint.json'
old_raw = native(A, old_request_path)
assert bind(old_raw)['sha256'] == '7a8f8f13c96d8a4c93a720a95aa180287350c5288ea2718d69e47d289a862dfd'
old = json.loads(old_raw)
assert old['source_commit'] == S
guard = (D/'expected-rel-unfold.lean').read_bytes()
assert bind(guard)['sha256'] == NEW
old_guard = old['contract']['content'].encode()
assert bind(old_guard)['sha256'] == OLD
assert guard.count(b'  unfold originalRel\n') == 1
assert guard.replace(b'  unfold originalRel\n', b'', 1) == old_guard
for item in old['modules']+old['data']:
    assert bind(native(S, item['path'])) == {k:item[k] for k in ['bytes','sha256','git_blob']}
assert len(old['modules']) == 6 and len(old['theorems']) == 9
assert old['compile_timeout_seconds'] == old['kernel_timeout_seconds'] == 1800

files = []
for name in ['expected-rel-unfold.lean', 'guard-rel-unfold.diff', 'guard-rel-unfold-review.json']:
    path = P+'contract/'+name
    b = write(R/path, (D/name).read_bytes())
    files.append({'path':path, **b})
independent_path = 'verification/erdos128/session-82f0/review/compact-checker/post-d1-handoff/guard-rel-unfold-independent-review.json'
independent = (R/independent_path).read_bytes()
assert bind(independent)['sha256'] == 'd0126e82e21eae66dc2b207db5370de1709c8204a64430fa3e6404ecd968cd74'
files.append({'path':independent_path, **bind(independent)})

reader_root = D/'retry-rel'
reader_records = []
for name in ['authenticate_gpath.py','authenticate_gpath_failure.py','archive_gpath.py']:
    raw = (D/name).read_bytes()
    if name != 'archive_gpath.py':
        assert raw.count(OLD.encode()) == 1
        new = raw.replace(OLD.encode(), NEW.encode(), 1)
        assert new.replace(NEW.encode(), OLD.encode(), 1) == raw
    else:
        assert OLD.encode() not in raw
        new = raw
    write(reader_root/name, new)
    path = H+'readers/guard-rel-unfold/'+name
    files.append({'path':path, **write(R/path,new)})
    reader_records.append({'name':name,'original':bind(raw),'repaired':bind(new),
                           'only_guard_hash_replaced':name!='archive_gpath.py',
                           'inverse_recovers_original':True})
reader_review = {
    'session_id':SESSION, 'kind':'GUARD_HASH_ONLY_READER_BINDING_UPDATE',
    'source_commit':S, 'original_guard_sha256':OLD, 'repaired_guard_sha256':NEW,
    'original_adaptation':bind((D/'authenticator-adaptation.json').read_bytes()),
    'original_root_review_sha256':'a068d7925534d8ebcf25916ff91456757cebebd0bda35dd9a615b3bbcb0172e2',
    'files':reader_records, 'all_authentication_logic_unchanged':True,
    'registered_stock_verdict':None,
}
reader_review_raw=(json.dumps(reader_review, sort_keys=True, indent=2)+'\n').encode()
write(reader_root/'authenticator-adaptation.json',reader_review_raw)
path=H+'readers/guard-rel-unfold/authenticator-adaptation.json'
files.append({'path':path,**write(R/path,reader_review_raw)})

review_path = H+'requests/gpath14-original-endpoint-rel-unfold.review.json'
review = {
    'session_id':SESSION,'kind':'IMMUTABLE_GPATH_GUARD_ONLY_RETRY_REVIEW',
    'reviewed_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'source_commit':S,'source_tree':old['source_tree'],
    'prior_activation':A,'prior_request':{'path':old_request_path,**bind(old_raw)},
    'prior_run_id':48934951320,
    'actual_failure_stdout_sha256':'986d1841a5e7445c3ff950dde15b22bde14a64a6a6007d482f7d11bc971abf12',
    'original_guard':bind(old_guard),'repaired_guard':bind(guard),
    'only_guard_proof_delta':'Add unfold originalRel immediately before unchanged decide +kernel in relation_exact_type.',
    'exact_inverse_recovers_original_guard':True,
    'all_six_source_modules_unchanged':old['modules'],
    'all_source_data_bindings_unchanged':old['data'],
    'historical_original_guard_data_binding_retained':True,
    'compiled_literal_guard_is_embedded_repaired_contract':True,
    'all_statement_and_table_bytes_unchanged':True,
    'independent_guard_review':{'path':independent_path,**bind(independent)},
    'reader_binding_update':reader_records,
    'strict_warning_as_error':True,'fresh_external_kernel_checker':True,
    'compile_timeout_seconds':1800,'kernel_timeout_seconds':1800,
    'named_theorems_unchanged':old['theorems'],'automatic_theorem':'E128Expected82f0.exact_type',
    'only_permitted_axioms':['propext','Classical.choice','Quot.sound'],
    'scope':old['scope'],'hosted_retry_started':False,'registered_stock_verdict':None,
}
rb=dump(R/review_path,review)
files.append({'path':review_path,**rb})
request=copy.deepcopy(old)
request['contract']={'module':'E128Expected82f0','content':guard.decode(),**bind(guard)}
request['independent_contract_review']={'path':review_path,**rb}
assert {k:v for k,v in request.items() if k not in ['contract','independent_contract_review']} == {k:v for k,v in old.items() if k not in ['contract','independent_contract_review']}
request_path=H+'requests/gpath14-original-endpoint-rel-unfold.json'
qb=dump(R/request_path,request)
files.append({'path':request_path,**qb})
active_path=H+'active-rel-unfold.draft.json'
active={'session_id':SESSION,'attempt':'gpath-original-rel-decide-unfold-2',
        'request':request_path,'request_sha256':qb['sha256'],'source_commit':S,
        'support_scope':old['support_scope'],'scope':old['scope'],'registered_stock_verdict':None}
ab=dump(R/active_path,active)
files.append({'path':active_path,**ab})
script_path=P+'contract/freeze-rel-unfold-request.py'
files.append({'path':script_path,**write(R/script_path,Path(__file__).read_bytes())})
stage_path=H+'guard-rel-unfold-staging-manifest.json'
stage={'session_id':SESSION,'status':'FROZEN_GUARD_ONLY_RETRY_REQUIRES_PARENT_REQUEST_REVIEW',
       'source_commit':S,'request':qb,'guard':bind(guard),'files':files,
       'active_selector_modified':False,'workflow_modified':False,'proof_sources_modified':False}
sb=dump(R/stage_path,stage)
files.append({'path':stage_path,**sb})
ready={'session_id':SESSION,'purpose':'Same-source GPath guard-only retry after parent review',
       'source_commit':S,'request_sha256':qb['sha256'],'guard_sha256':NEW,'files':files,
       'after_parent_review_activation_copies':[{'source_path':active_path,'destination_path':H+'active.json',**ab}],
       'strict_and_kernel_pairs':7,'named_axiom_targets':10,'registered_stock_verdict':None}
ready_path=D/'guard-rel-unfold-ready.json'
dump(ready_path,ready)
print(json.dumps({'ready':str(ready_path),'files':len(files),'request':qb,'guard':bind(guard),'source':S,'active_unchanged':True},indent=2))
