#!/usr/bin/env python3
"""Read-only three-byte E107 source review; SESSION_ID sess-20261211-2255-82f0."""
from pathlib import Path
import datetime
import difflib
import hashlib
import json
import os
import subprocess
import zipfile

R=Path('/workspace/scratch/91ecf0fdc17d/proofscope-e107-82f0')
D=Path('/workspace/scratch/91ecf0fdc17d/e107-preflight-82f0')
OUT=Path(__file__).resolve().parent
P='verification/e107-reduced-9538/session-82f0/canonical-interface/'
BASE='b6e1c930043bbd5dbd883a7db46735e5ce6b2135'
CLAIM='f5c687fe1a81643dd9bc89615f54710ca72df406'
SESSION='sess-20261211-2255-82f0'

def bind(raw):
    return {'bytes':len(raw),'sha256':hashlib.sha256(raw).hexdigest(),
            'git_blob':hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()}

def show(commit,path):
    return subprocess.check_output(['git','show',commit+':'+path],cwd=R,
                                   env={**os.environ,'GIT_NO_LAZY_FETCH':'1'})

def dump(path,value):
    path.write_bytes((json.dumps(value,sort_keys=True,indent=2)+'\n').encode())

request_raw=(D/'raw/request.json').read_bytes()
assert bind(request_raw)['sha256']=='581eb089ed553346914a306dd22a4d884a5d3114919d94ab23bb5fcc1084311f'
request=json.loads(request_raw)
preflight=json.loads((D/'preflight-report.json').read_bytes())
archive=D/'original-failure-48930296156.zip'
assert bind(archive.read_bytes())['sha256']=='8bb98bb26c1172ad67b59850e8cb1e24e29f6162aaf1e1713f6074382406b545'
repair_path=R/P/'source-repair/repair.json'
repair=json.loads(repair_path.read_bytes())
assert repair['claim_commit']==CLAIM and repair['original_source_commit']==BASE
rows=[];diffs=[]
with zipfile.ZipFile(archive) as z:
    for stage,expected in zip(request['stages'],repair['source_rows']):
        prior=next(s for s in preflight['sources'] if s['id']==stage['id'])
        old=z.read(prior['member'])
        assert bind(old)=={k:stage[k] for k in ['bytes','sha256','git_blob']}
        assert old==show(BASE,stage['source_path'])==show(CLAIM,stage['source_path'])
        assert stage['source_path']==expected['original_path']
        newpath='lemmas/E107Session82f0/Prototype/'+stage['id'].capitalize()+'.lean'
        new=(R/newpath).read_bytes()
        pos=old.index(b'/-\n')+2
        assert pos==expected['zero_based_insertion_offset']
        assert new==old[:pos]+b'!'+old[pos:]
        assert new[:pos]+new[pos+1:]==old and len(new)==len(old)+1
        assert old.count(b'/-!')==0 and new.count(b'/-!')==1
        assert old.startswith(b'import ') and old[:pos-2].strip().startswith(b'import ')
        assert bind(old)==expected['original'] and bind(new)==expected['repaired']
        original_worktree=R/stage['source_path']
        if original_worktree.exists():
            assert original_worktree.read_bytes()==old
        diffs.append(''.join(difflib.unified_diff(old.decode().splitlines(True),new.decode().splitlines(True),
                                               fromfile=stage['source_path'],tofile=newpath)))
        rows.append({'id':stage['id'],'original_path':stage['source_path'],'repaired_path':newpath,
                     'original':bind(old),'repaired':bind(new),'insertion_offset':pos,
                     'inserted_byte':'!','exact_inverse_preserves_all_other_bytes':True,
                     'original_native_and_artifact_bytes_equal':True,
                     'proof_type_data_imports_namespace_and_credit_text_unchanged':True,
                     'original_worktree_present':original_worktree.exists()})
assert ''.join(diffs).encode()==(R/P/'source-repair/source.patch').read_bytes()
controls=[
 ('verification/e107-reduced-9538/session-n2xr/canonical-interface/gate/check.py','raw/check.py'),
 ('verification/e107-reduced-9538/session-n2xr/canonical-interface/gate/request.json','raw/request.json'),
 ('.github/workflows/e107-canonical-n2xr.yml','raw/e107-canonical-n2xr.yml'),
]
original_controls=[]
for path,rawpath in controls:
    b=(D/rawpath).read_bytes()
    assert b==show(BASE,path)==show(CLAIM,path)
    if (R/path).exists():assert (R/path).read_bytes()==b
    original_controls.append({'path':path,**bind(b),'unchanged_at_claim':True})
failure=json.loads((D/'raw/native-root-compiler.stdout').read_bytes())
assert failure['kind']=='linter.style.moduleDocstring' and failure['severity']=='error'
assert json.loads((D/'raw/native-root-compiler.json').read_bytes())['exit_code']==1
for sid in ['root','child','leaf']:
    v=json.loads((D/('raw/stock-'+sid+'-verdict.json')).read_bytes())
    assert v['verdict']=='accepted' and v['ok'] is True
report={
 'session_id':SESSION,'kind':'INDEPENDENT_E107_THREE_BYTE_DOCUMENTATION_SOURCE_REVIEW',
 'observed_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
 'status':'PASS_SOURCE_DELTA_ONLY_STRICT_COMPLETION_REQUIRED',
 'claim_commit':CLAIM,'original_source_commit':BASE,'original_run':48930296156,
 'original_worker':'3600b977b8e9ca8656fd1f7fe5aff5dff3ced5b1',
 'original_request':bind(request_raw),'original_failure_zip':bind(archive.read_bytes()),
 'original_failure_stdout':bind((D/'raw/native-root-compiler.stdout').read_bytes()),
 'root_source_repair_record':bind(repair_path.read_bytes()),
 'exact_patch':bind((R/P/'source-repair/source.patch').read_bytes()),
 'sources':rows,'total_added_bytes':3,'original_controls':original_controls,
 'review_method':'Independently match original artifact candidate bytes to both native original/claim commits; insert and reverse exactly one exclamation mark in each existing post-import attribution comment. Compare exact full bytes and published patch.',
 'three_stock_stages_preserved':True,'four_strict_compile_kernel_pairs_required':True,
 'seven_named_axiom_reports_required':True,'three_exact_public_examples_required':True,
 'all_original_source_credit_retained':True,'new_Lean_or_stock_execution':False,
 'root_problem_proved':False,'all_990_canonical_leaves_proved':False,'publication_performed':False,
 'scope':'Only genuine conditional root / singleton21-rest child / sample21 leaf prototype documentation and later strict completion; no full-990 or publishing ownership.',
 'reviewer_program':bind(Path(__file__).read_bytes()),
}
report_path=OUT/'source-review.json';dump(report_path,report)
files=[{'path':str(p.relative_to(R)),**bind(p.read_bytes())} for p in [Path(__file__),report_path]]
manifest={'session_id':SESSION,'purpose':'Independent exact source delta review only','files':files}
stage=OUT/'source-review-staging.json';dump(stage,manifest)
print(json.dumps({'report':str(report_path),'binding':bind(report_path.read_bytes()),
                  'manifest':str(stage),'manifest_binding':bind(stage.read_bytes()),
                  'source_count':3,'total_inserted_bytes':3,'Lean_acceptance':False},indent=2))
