"""Recheck a downloaded owned-verifier artifact against independently fetched metadata.

Usage: python verify_w08_native_artifact.py RUN_DIRECTORY
The run directory must contain artifact.zip and EXPECTED_CONTEXT.json, supplied
from GitHub metadata and the immutable request, not from the artifact itself.
"""
from pathlib import Path, PurePosixPath
import hashlib
import importlib.util
import json
import re
import sys
import zipfile

ROOT = Path('/workspace/scratch/860df6b767a1')
HERE = Path(sys.argv[1]).resolve()
CTX = json.loads((HERE / 'EXPECTED_CONTEXT.json').read_text())
E = HERE / 'evidence'
ADAPTER = ROOT / 'open-math-agents/research/math-fleet/workers/w08/helper-verifier/verify.py'
spec = importlib.util.spec_from_file_location('reviewed_verifier', ADAPTER)
v = importlib.util.module_from_spec(spec)
spec.loader.exec_module(v)
assert v.digest(ADAPTER.read_bytes()) == 'b8bbfc9c6580f1dee4e75bf8044f1c204348c2073158ebcc2d8427670b3d8823'
archive = (HERE / 'artifact.zip').read_bytes()
assert v.digest(archive) == CTX['archive_sha256']

with zipfile.ZipFile(HERE / 'artifact.zip') as z:
    infos = z.infolist()
    assert len({i.filename for i in infos}) == len(infos), 'Duplicate ZIP members'
    for i in infos:
        p = PurePosixPath(i.filename)
        assert not p.is_absolute() and '..' not in p.parts and '\\' not in i.filename
        assert not i.is_dir(), 'Expected only regular artifact files'
        assert (i.external_attr >> 16) & 0o170000 in (0, 0o100000)
    assert sum(i.file_size for i in infos) < 10_000_000
    E.mkdir(exist_ok=True)
    for i in infos:
        dest = E / i.filename
        dest.parent.mkdir(parents=True, exist_ok=True)
        content = z.read(i)
        if dest.exists():
            assert dest.read_bytes() == content
        else:
            dest.write_bytes(content)

manifest = {}
for line in (E / 'SHA256SUMS').read_text().splitlines():
    sha, name = line.split('  ', 1)
    assert name not in manifest and re.fullmatch('[0-9a-f]{64}', sha)
    assert not PurePosixPath(name).is_absolute() and '..' not in PurePosixPath(name).parts
    manifest[name] = sha
    assert v.digest((E / name).read_bytes()) == sha, name
assert set(manifest) == {str(p.relative_to(E)) for p in E.rglob('*')
                         if p.is_file() and p.name != 'SHA256SUMS'}
assert set(manifest) | {'SHA256SUMS'} == {i.filename for i in infos}

raw = (E / 'request.json').read_bytes()
assert raw == Path(CTX['immutable_request_path']).read_bytes()
assert v.digest(raw) == CTX['request_sha256']
request = v.validate_request(raw)
assert v.verification_key(request) == CTX['verification_key']
validation = v.read_json(E / 'validation.json')
provenance = v.read_json(E / 'provenance.json')
result = v.read_json(E / 'result.json')
assert validation['status'] == 'validated'
for record in (validation, result):
    assert record['workflow_commit'] == CTX['workflow_commit']
    assert str(record['run_id']) == str(CTX['run_id'])
    assert str(record['run_attempt']) == str(CTX['run_attempt'])
    assert record['verification_key'] == CTX['verification_key']
assert set(validation['changed_paths']) == set(CTX['changed_paths'])
assert provenance['adapter_sha256'] == v.digest(ADAPTER.read_bytes())
assert provenance['workflow_sha256'] == 'e907472b9d67f1d12ee39083e6523ea784ea6e4a026a61918a991f8da819a680'
before = v.read_json(E / 'environment.json')
after = v.read_json(E / 'environment-after.json')
assert before == after
assert before['pins'] == v.PINS
reference = v.read_json(ROOT / 'target-analysis/w08-native-run1/ARTIFACT_VERIFICATION.json')['actual_runtime']
assert before['packages'] == reference['packages']
assert before['packages']['mathlib'] == v.PINS['mathlib_commit']
assert v.PINS['lean_commit'] in before['versions']['lean']
assert re.search(r'\bversion 4\.33\.1(?:[, )])', before['versions']['lean'])
assert before['fc_manifest_sha256'] == 'c8ffc0d59f492007162fe54c68396e4b9f2f305fcf69210a7fbaf0b18fcd8cd9'
assert not result['official_checked'] and not result['catalog_acceptance']
assert not (E / 'adapter-error.json').exists()

remote = '/home/runner/work/open-math-agents/open-math-agents'
entries, verified = [], []
outcomes = {h['id']: h for h in result['helpers']}
assert len(outcomes) == len(result['helpers'])
assert set(outcomes) == {h['id'] for h in request['helpers']}
for h in request['helpers']:
    p = E / h['id']
    source, guard = (p / 'source.lean').read_bytes(), (p / 'guard.lean').read_bytes()
    for role, data, limit in [('source', source, v.MAX_SOURCE_BYTES), ('guard', guard, v.MAX_GUARD_BYTES)]:
        v.verify_blob(h[role], data, '100644', v.blob_id(data), limit)
    assembled, audit = v.assembled_bytes(h, source, guard)
    assert (p / 'assembled.lean').read_bytes() == assembled
    assert (p / 'audit.lean').read_bytes() == audit
    entries.append(v.input_entry(h, assembled))
    invocation = v.read_json(p / 'invocation.json')
    assert invocation['argv'] == [remote + '/.elan/bin/lake', 'env', 'lean',
                                   remote + '/helper-evidence/' + h['id'] + '/assembled.lean']
    assert invocation['cwd'] == remote + '/fc'
    assert invocation['timeout_seconds'] == 600 and type(invocation['timed_out']) is bool
    out = outcomes[h['id']]
    code = invocation['exit_code']
    assert type(code) is int
    assert out['compiler_exit_code'] == code
    assert out['assembled_sha256'] == v.digest(assembled)
    names = [d[k] for d in h['declarations'] for k in ('name', 'guard_name')]
    log = (p / 'compile.log').read_text()
    item = dict(id=h['id'], status=out['status'], compiler_exit_code=code,
                source_sha256=h['source']['sha256'], guard_sha256=h['guard']['sha256'])
    if out['status'] == 'kernel_checked':
        assert code == 0 and not invocation['timed_out']
        reports = v.parse_axioms(log, names)
        assert reports == v.read_json(p / 'axioms.json') == out['axioms']
        assert 'sorryAx' not in log
        item.update(selected_source_statements=len(h['declarations']), actual_reports=len(reports),
                    actual_axioms={name: r['axioms'] for name, r in reports.items()})
    else:
        assert out['status'] in ('rejected', 'fault') and out['reason']
        assert code != 0 or invocation['timed_out']
        item.update(reason=out['reason'], timed_out=invocation['timed_out'])
    verified.append(item)
v.verify_provenance(raw, validation, provenance, entries)
statuses = {x['status'] for x in verified}
aggregate = 'fault' if 'fault' in statuses else 'rejected' if 'rejected' in statuses else 'kernel_checked'
assert result['status'] == aggregate
assert CTX['workflow_conclusion'] == ('success' if aggregate == 'kernel_checked' else 'failure')
report = dict(status='complete_artifact_independently_rechecked', reviewer='/root',
              run_id=CTX['run_id'], job_id=CTX['job_id'], artifact_id=CTX['artifact_id'],
              workflow_commit=result['workflow_commit'], archive_sha256=v.digest(archive),
              manifest_files_verified=len(manifest), runtime_before_after_equal=True,
              actual_runtime=before, aggregate_status=aggregate, helpers=verified,
              newly_verified_source_statements=sum(x.get('selected_source_statements', 0) for x in verified),
              successful_source_and_guard_reports=sum(x.get('actual_reports', 0) for x in verified),
              scope='Selected helper statements only. No catalog or parent acceptance inferred. Rejected inputs remain rejected.')
(HERE / 'ARTIFACT_VERIFICATION.json').write_text(json.dumps(report, indent=2) + '\n')
print(json.dumps({k: val for k, val in report.items() if k not in ('helpers', 'actual_runtime')}))
print(json.dumps([{'id': x['id'], 'status': x['status'], 'reports': x.get('actual_reports', 0)} for x in verified]))
