from pathlib import Path
import hashlib, importlib.util, json, re

ROOT=Path('/workspace/scratch/860df6b767a1')
HERE=ROOT/'target-analysis/w08-native-run1'
E=HERE/'evidence'
ADAPTER=ROOT/'open-math-agents/research/math-fleet/workers/w08/helper-verifier/verify.py'
spec=importlib.util.spec_from_file_location('reviewed_verifier',ADAPTER)
v=importlib.util.module_from_spec(spec);spec.loader.exec_module(v)
assert v.digest(ADAPTER.read_bytes())=='b8bbfc9c6580f1dee4e75bf8044f1c204348c2073158ebcc2d8427670b3d8823'
assert v.digest((HERE/'artifact.zip').read_bytes())=='7f561dea1f6cb542a71dedcefdb6fe9ec3db2e75c644e6e3032071f71eb6d3f7'
manifest={}
for line in (E/'SHA256SUMS').read_text().splitlines():
    sha,name=line.split('  ',1)
    assert name not in manifest
    manifest[name]=sha
    assert v.digest((E/name).read_bytes())==sha,name
assert set(manifest)=={str(p.relative_to(E)) for p in E.rglob('*') if p.is_file() and p.name!='SHA256SUMS'}
raw=(E/'request.json').read_bytes();request=v.validate_request(raw)
assert v.digest(raw)=='9a992a15ea4ca236db1a6289a57761d03052052045f14516a0ad9c88722248ea'
validation=v.read_json(E/'validation.json');provenance=v.read_json(E/'provenance.json');result=v.read_json(E/'result.json')
assert validation['status']=='validated'
assert validation['workflow_commit']==result['workflow_commit']=='b2824a4244764d73f4c62909f043194a4e56ce86'
assert str(validation['run_id'])==str(result['run_id'])=='46361746833'
assert str(validation['run_attempt'])==str(result['run_attempt'])=='1'
assert set(validation['changed_paths'])<=set(json.loads((ROOT/'w08-native-verifier-tree.json').read_text())[i]['path'] for i in range(11))
assert provenance['adapter_sha256']==v.digest(ADAPTER.read_bytes())
assert provenance['workflow_sha256']=='e907472b9d67f1d12ee39083e6523ea784ea6e4a026a61918a991f8da819a680'
before=v.read_json(E/'environment.json');after=v.read_json(E/'environment-after.json')
assert before==after
assert before['pins']==v.PINS
assert before['packages']['mathlib']==v.PINS['mathlib_commit']
assert v.PINS['lean_commit'] in before['versions']['lean']
assert re.search(r'\bversion 4\.33\.1(?:[, )])',before['versions']['lean'])
assert before['fc_manifest_sha256']=='c8ffc0d59f492007162fe54c68396e4b9f2f305fcf69210a7fbaf0b18fcd8cd9'
assert not result['official_checked'] and not result['catalog_acceptance']
assert not (E/'adapter-error.json').exists()

remote='/home/runner/work/open-math-agents/open-math-agents'
entries=[];verified=[]
outcomes={h['id']:h for h in result['helpers']}
assert set(outcomes)=={h['id'] for h in request['helpers']}
for h in request['helpers']:
    p=E/h['id'];source=(p/'source.lean').read_bytes();guard=(p/'guard.lean').read_bytes()
    for role,b,limit in [('source',source,v.MAX_SOURCE_BYTES),('guard',guard,v.MAX_GUARD_BYTES)]:
        v.verify_blob(h[role],b,'100644',v.blob_id(b),limit)
    assembled,audit=v.assembled_bytes(h,source,guard)
    assert (p/'assembled.lean').read_bytes()==assembled
    assert (p/'audit.lean').read_bytes()==audit
    entries.append(v.input_entry(h,assembled))
    invocation=v.read_json(p/'invocation.json')
    assert invocation['argv']==[remote+'/.elan/bin/lake','env','lean',remote+'/helper-evidence/'+h['id']+'/assembled.lean']
    assert invocation['cwd']==remote+'/fc'
    assert invocation['timeout_seconds']==600 and invocation['timed_out'] is False
    out=outcomes[h['id']]
    assert out['compiler_exit_code']==invocation['exit_code']
    assert out['assembled_sha256']==v.digest(assembled)
    names=[d[k] for d in h['declarations'] for k in ('name','guard_name')]
    log=(p/'compile.log').read_text()
    if h['id']=='erdos396-mersenne-alignment':
        assert out['status']=='rejected' and invocation['exit_code']==1
        assert 'error:' in log and 'sorryAx' in log
        verified.append(dict(id=h['id'],status='rejected',compiler_exit_code=1,
                             source_sha256=h['source']['sha256'],reason='Actual Lean proof/API errors; forbidden sorryAx in failed declaration reports'))
    else:
        assert invocation['exit_code']==0 and out['status']=='kernel_checked'
        reports=v.parse_axioms(log,names)
        assert reports==v.read_json(p/'axioms.json')==out['axioms']
        assert 'sorryAx' not in log
        verified.append(dict(id=h['id'],status='kernel_checked',compiler_exit_code=0,
                             source_sha256=h['source']['sha256'],guard_sha256=h['guard']['sha256'],
                             selected_source_statements=len(h['declarations']),actual_reports=len(reports),
                             actual_axioms={name:r['axioms'] for name,r in reports.items()}))
v.verify_provenance(raw,validation,provenance,entries)
assert result['status']=='rejected'
report=dict(status='complete_artifact_independently_rechecked',reviewer='/root',
            run_id=46361746833,job_id=141658230465,artifact_id=15351310342,
            workflow_commit=result['workflow_commit'],archive_sha256=v.digest((HERE/'artifact.zip').read_bytes()),
            manifest_files_verified=len(manifest),runtime_before_after_equal=True,
            actual_runtime=before,aggregate_status='rejected',helpers=verified,
            newly_verified_source_statements=10,successful_source_and_guard_reports=20,
            scope='Ten selected helper statements checked; not ten catalog or parent solutions. Failed alignment module remains rejected.')
(HERE/'ARTIFACT_VERIFICATION.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({k:val for k,val in report.items() if k not in ('helpers','actual_runtime')}))
print(json.dumps([{'id':x['id'],'status':x['status'],'reports':x.get('actual_reports',0)} for x in verified]))
