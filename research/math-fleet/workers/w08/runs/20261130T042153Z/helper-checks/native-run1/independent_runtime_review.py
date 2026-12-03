"""Verify authentic run evidence independently. Does not invoke or rerun Lean."""
from pathlib import Path, PurePosixPath
from datetime import datetime, timezone
import hashlib
import importlib.util
import json
import re
import zipfile

BASE=Path('/workspace/scratch/860df6b767a1')
OUT=BASE/'target-analysis/w08-native-run1'
EV=OUT/'evidence'
REPO=BASE/'open-math-agents'
def sha(raw): return hashlib.sha256(raw).hexdigest()
def blob(raw): return hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()
def info(path):
    raw=path.read_bytes()
    return {'path':str(path),'bytes':len(raw),'sha256':sha(raw)}
def js(path): return json.loads(path.read_text())

remote=js(OUT/'INDEPENDENT_REMOTE_METADATA.json')
prior=js(BASE/'target-analysis/w08-native-prepare/INDEPENDENT_REVIEW.json')
run=remote['run']
assert run['id']==46361746833 and run['head_sha']=='b2824a4244764d73f4c62909f043194a4e56ce86'
assert run['status']=='completed' and run['conclusion']=='failure' and run['event']=='push'
assert run['head_branch']=='research/math-fleet/w08' and run['run_attempt']==1
assert remote['artifacts']['total_count']==1
artifact=remote['artifacts']['artifacts'][0]
assert artifact['id']==15351310342 and artifact['workflow_run']['head_sha']==run['head_sha']
archive_raw=(OUT/'artifact.zip').read_bytes()
assert len(archive_raw)==artifact['size_in_bytes']==44567
assert artifact['digest']=='sha256:'+sha(archive_raw)
assert sha(archive_raw)=='7f561dea1f6cb542a71dedcefdb6fe9ec3db2e75c644e6e3032071f71eb6d3f7'
assert artifact['expired'] is False
archive=zipfile.ZipFile(OUT/'artifact.zip')
entries=archive.infolist()
assert len(entries)==37 and len({i.filename for i in entries})==37
for entry in entries:
    name=entry.filename
    path=PurePosixPath(name)
    assert not path.is_absolute() and str(path)==name and '..' not in path.parts and not entry.is_dir()
    assert ((entry.external_attr>>16)&0o170000) != 0o120000
    assert archive.read(name)==(EV/name).read_bytes()
manifest={}
for line in (EV/'SHA256SUMS').read_text().splitlines():
    digest,name=line.split('  ',1)
    assert re.fullmatch('[0-9a-f]{64}',digest) and name not in manifest
    assert sha((EV/name).read_bytes())==digest
    manifest[name]=digest
assert len(manifest)==36
assert set(manifest)==set(archive.namelist())-{'SHA256SUMS'}
assert {str(p.relative_to(EV)) for p in EV.rglob('*') if p.is_file()}==set(archive.namelist())

request_raw=(EV/'request.json').read_bytes()
assert sha(request_raw)==prior['request']['sha256']
adapter=REPO/'research/math-fleet/workers/w08/helper-verifier/verify.py'
assert sha(adapter.read_bytes())==prior['adapter']['sha256']
spec=importlib.util.spec_from_file_location('reviewed_adapter',adapter)
v=importlib.util.module_from_spec(spec)
spec.loader.exec_module(v)
request=v.validate_request(request_raw)
validation=js(EV/'validation.json')
provenance=js(EV/'provenance.json')
result=js(EV/'result.json')
before=js(EV/'environment.json')
after=js(EV/'environment-after.json')
assert before==after and before['pins']==provenance['pins']==v.PINS
assert before['packages']['mathlib']==v.PINS['mathlib_commit']
assert v.PINS['lean_commit'] in before['versions']['lean']
assert 'version 4.33.1,' in before['versions']['lean']
assert before['fc_manifest_sha256']=='c8ffc0d59f492007162fe54c68396e4b9f2f305fcf69210a7fbaf0b18fcd8cd9'
assert sha((EV/'environment.json').read_bytes())==sha((EV/'environment-after.json').read_bytes())
assert validation['status']=='validated'
for rec in [validation,result]:
    assert rec['run_id']==str(run['id']) and rec['run_attempt']=='1' and rec['workflow_commit']==run['head_sha']
    assert rec['verification_key']==prior['verification_key']
assert v.verification_key(request)==prior['verification_key']==provenance['verification_key']
assert validation['request_sha256']==sha(request_raw)
assert provenance['adapter_sha256']==prior['adapter']['sha256']
assert provenance['workflow_sha256']==prior['workflow']['sha256']
assert result['status']=='rejected' and not result['official_checked'] and not result['catalog_acceptance']
assert not result['new_mathematical_result_claimed']
assert len(remote['commit']['parents'])==1
remote_files={x['filename']:x for x in remote['commit']['files']}
assert set(validation['changed_paths'])==set(remote_files)
assert all(p==v.WORKFLOW_PATH or p.startswith(v.PREFIX) for p in remote_files)
assert remote_files[v.PREFIX+'verify.py']['sha']==blob(adapter.read_bytes())
assert remote_files[v.WORKFLOW_PATH]['sha']==prior['workflow']['git_blob']
assert remote_files[v.REQUEST_PATH]['sha']==blob(request_raw)

original_inputs={x['id']:x for x in prior['helpers']}
outcomes={x['id']:x for x in result['helpers']}
bindings=[]
verified=[]
expected_runner='/home/runner/work/open-math-agents/open-math-agents'
report_pattern=re.compile(r"'([^'\n]+)' depends on axioms: \[([^\]]*)\]")
for item in request['helpers']:
    directory=EV/item['id']
    source=(directory/'source.lean').read_bytes()
    guard=(directory/'guard.lean').read_bytes()
    old=original_inputs[item['id']]
    for role,raw in [('source',source),('guard',guard)]:
        ref=item[role]
        v.verify_blob(ref,raw,old[role]['mode'],old[role]['git_blob'],v.MAX_SOURCE_BYTES if role=='source' else v.MAX_GUARD_BYTES)
        assert all(ref[k]==old[role][k] for k in ref)
    assembled,audit=v.assembled_bytes(item,source,guard)
    assert assembled==(directory/'assembled.lean').read_bytes()
    assert audit==(directory/'audit.lean').read_bytes()
    assert sha(assembled)==old['assembled_sha256']==outcomes[item['id']]['assembled_sha256']
    bindings.append(v.input_entry(item,assembled))
    invocation=js(directory/'invocation.json')
    assert invocation['argv']==[expected_runner+'/.elan/bin/lake','env','lean',expected_runner+'/helper-evidence/'+item['id']+'/assembled.lean']
    assert invocation['cwd']==expected_runner+'/fc' and invocation['timeout_seconds']==600 and invocation['timed_out'] is False
    log=(directory/'compile.log').read_text()
    names=[d[k] for d in item['declarations'] for k in ['name','guard_name']]
    actual={}
    for m in report_pattern.finditer(log):
        assert m[1] not in actual
        actual[m[1]]={'axioms':sorted(s.strip() for s in m[2].split(',') if s.strip()),'actual_report':m[0]}
    assert set(actual)==set(names)
    if item['id']=='erdos396-mersenne-alignment':
        assert invocation['exit_code']==1 and outcomes[item['id']]['status']=='rejected'
        assert all('sorryAx' in x['axioms'] for x in actual.values())
        assert ':196:36: error:' in log and 'Unknown constant `Nat.isSquare_iff_even_factorization.mpr`' in log
        status='rejected_not_kernel_checked'
    else:
        assert invocation['exit_code']==0 and outcomes[item['id']]['status']=='kernel_checked'
        assert not report_pattern.sub('',log).strip()
        assert all(set(x['axioms'])<={'propext','Classical.choice','Quot.sound'} for x in actual.values())
        assert actual==outcomes[item['id']]['axioms']==js(directory/'axioms.json')
        status='independently_confirmed_kernel_checked'
    verified.append({'id':item['id'],'status':status,'selected_source_statements':len(item['declarations']),'declarations':item['declarations'],'source_sha256':sha(source),'guard_sha256':sha(guard),'assembled_sha256':sha(assembled),'compiler_exit_code':invocation['exit_code'],'timeout':False,'actual_axiom_reports':actual,'compile_log':info(directory/'compile.log'),'invocation':info(directory/'invocation.json')})
v.verify_provenance(request_raw,validation,provenance,bindings)
good=[x for x in verified if x['status']=='independently_confirmed_kernel_checked']
assert len(good)==3 and sum(x['selected_source_statements'] for x in good)==10
assert sum(len(x['actual_axiom_reports']) for x in good)==20
job_log=(OUT/'job.log').read_text()
assert 'SHA256 digest of uploaded artifact zip is '+sha(archive_raw) in job_log
assert 'Artifact ID 15351310342' in job_log

review={
 'schema_version':1,'reviewer':'/root/github_status','reviewed_at_utc':datetime.now(timezone.utc).isoformat(),
 'status':'PASS_evidence_integrity_with_three_individually_kernel_checked_helpers_and_one_rejected_helper',
 'repository':'tharunekam/open-math-agents','run':run,'artifact':artifact,
 'archive':info(OUT/'artifact.zip'),'archive_entries':37,'manifest_verified_files':36,
 'job_log':info(OUT/'job.log'),'remote_metadata':info(OUT/'INDEPENDENT_REMOTE_METADATA.json'),
 'source_infrastructure_review':info(BASE/'target-analysis/w08-native-prepare/INDEPENDENT_REVIEW.json'),
 'runtime_before_after_identical':True,'runtime':before,
 'request_sha256':sha(request_raw),'verification_key':prior['verification_key'],
 'adapter_sha256':provenance['adapter_sha256'],'workflow_sha256':provenance['workflow_sha256'],
 'independently_checked':['GitHub run and artifact metadata, immutable commit and allowed changed paths','Archive SHA256 matches remote digest and actual upload log','Every manifest hash and archive entry equals the extracted evidence','Source/guard blob, SHA256 and exact assembled/audit bytes match the independently reviewed immutable inputs','Actual runtime pins, compiler commit, all recorded dependencies and before/after identity','Full actual successful logs contain exactly the selected source-and-guard reports and only allowed transitive axioms','Actual invocation arguments, cwd, exit codes and no-timeout flags','Provenance and request hashes; aggregate rejection retained accurately'],
 'helpers':verified,
 'confirmed_successful_helpers':3,'confirmed_selected_source_statements':10,'confirmed_actual_axiom_reports':20,
 'aggregate_job_conclusion':'failure','aggregate_adapter_status':'rejected',
 'failure_scope':'The composed Mersenne alignment helper failed elaboration at a quotient positivity proof and an unavailable square-factorization API; both selected reports contain sorryAx. It is not certified by this review.',
 'next_step':'Repair and re-review only the rejected composed helper; do not requeue the three successful immutable inputs as new work.',
 'official_catalog_acceptance':False,'parent_problem_solved':False,
 'reviewer_invoked_compiler':False,'actual_compiler_evidence_verified':True,
 'github_mutations_by_reviewer':False
}
(OUT/'INDEPENDENT_RUNTIME_REVIEW.json').write_text(json.dumps(review,indent=2)+'\n')
print(json.dumps({'status':review['status'],'successful_helpers':3,'selected_source_statements':10,'actual_axiom_reports':20,'review':info(OUT/'INDEPENDENT_RUNTIME_REVIEW.json')},indent=2))
