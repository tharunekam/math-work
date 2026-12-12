#!/usr/bin/env python3
"""Independently authenticate a failed development run; never accept the full gate."""
from pathlib import Path, PurePosixPath
import hashlib
import json
import re
import subprocess
import tarfile
import zipfile

ROOT = Path('/workspace/scratch/cd5ec1af1acf/e1052')
BASE = ROOT / 'verification/erdos1052/session-a0bd/endpoints'
HERE = BASE / 'development/second-run'
OUT = HERE / 'artifact'
HEAD = 'afca067a4a197964b2725e62d761a33ecdbbfd1b'
RUN, JOB, ARTIFACT = 48906473257, 150410555605, 16586333195
ZIP_SHA = 'bb56fd2bca4c71f50e61ed659e5c7910bba22aa50f4675185fffc83040c09db6'
PRIOR_ZIP = ROOT.parent / 'endpoint-second-run-48901059079.zip'
PRIOR_ZIP_SHA = 'abfdb5f7c37cba9c36a401b43c0896e68e4dfbe886708d1ad4d310775373edc6'

def sha(b):
    return hashlib.sha256(b).hexdigest()

def blob(b):
    return hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest()

def filehash(path):
    with path.open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()

def readjson(path):
    return json.loads(path.read_text())

def frozen(path):
    return subprocess.run(['git', 'show', HEAD + ':' + path], cwd=ROOT,
                          capture_output=True, check=True).stdout

def safe(path):
    p = PurePosixPath(path)
    return not p.is_absolute() and '..' not in p.parts and '\\' not in path

def strip_comments(text):
    # Lean block comments nest; line comments are also excluded from declaration scans.
    result, i, depth = [], 0, 0
    while i < len(text):
        if text.startswith('/-', i):
            depth += 1
            i += 2
        elif depth and text.startswith('-/', i):
            depth -= 1
            i += 2
        elif depth:
            i += 1
        elif text.startswith('--', i):
            end = text.find('\n', i)
            i = len(text) if end < 0 else end
        else:
            result.append(text[i])
            i += 1
    assert depth == 0
    return ''.join(result)

def norm(text):
    return re.sub(r'\s+', '', text)

def main():
    run = readjson(HERE / 'raw-run.json')
    jobs = readjson(HERE / 'raw-jobs.json')['jobs']
    artifacts = readjson(HERE / 'raw-artifacts.json')['artifacts']
    assert (run['id'], run['head_sha'], run['run_attempt'], run['status'], run['conclusion']) == (
        RUN, HEAD, 1, 'completed', 'failure')
    assert run['path'] == '.github/workflows/erdos1052-endpoint-development-a0bd.yml'
    assert len(jobs) == len(artifacts) == 1
    job, artifact = jobs[0], artifacts[0]
    assert (job['id'], job['head_sha'], job['run_attempt'], job['status'], job['conclusion']) == (
        JOB, HEAD, 1, 'completed', 'failure')
    assert (artifact['id'], artifact['size_in_bytes'], artifact['digest'], artifact['expired']) == (
        ARTIFACT, 21260, 'sha256:' + ZIP_SHA, False)
    assert artifact['workflow_run']['id'] == RUN and artifact['workflow_run']['head_sha'] == HEAD
    assert (HERE / 'artifact.zip').stat().st_size == 21260
    assert filehash(HERE / 'artifact.zip') == ZIP_SHA
    manifest = readjson(HERE / 'zip-member-manifest.json')
    member_rows = {r['path']: r for r in manifest['members']}
    with zipfile.ZipFile(HERE / 'artifact.zip') as z:
        assert z.testzip() is None
        assert len(z.namelist()) == len(set(z.namelist())) == 18
        assert set(z.namelist()) == set(member_rows)
        for info in z.infolist():
            assert safe(info.filename) and not info.is_dir()
            raw = z.read(info)
            assert raw == (OUT / info.filename).read_bytes()
            row = member_rows[info.filename]
            assert len(raw) == row['bytes'] and sha(raw) == row['sha256']

    request_bytes = (OUT / 'request.json').read_bytes()
    request = json.loads(request_bytes)
    request_path = 'verification/erdos1052/session-a0bd/endpoints/development/request.json'
    assert request_bytes == frozen(request_path)
    receipt = readjson(OUT / 'receipt.json')
    assert receipt['evidence_commit'] == HEAD and receipt['status'] == 'failed'
    assert receipt['development_compile_passed'] is False
    assert receipt['full_endpoint_acceptance'] is False
    assert receipt['independent_leanchecker_run'] is False
    assert receipt['official_stock_verdict'] is None
    assert receipt['error'] == {'type': 'AssertionError', 'message': 'fresh-type-and-axiom-audit'}
    assert receipt['axioms'] == {}
    assert request['full_acceptance_required'] is True
    assert (OUT / 'setup.exit').read_text().strip() == '0'
    lean_version = (OUT / 'lean-version.txt').read_text().strip()
    assert lean_version == receipt['lean_version']
    assert request['lean_commit'] in lean_version and 'version 4.33.1,' in lean_version
    pins = dict(line.split('\t') for line in (OUT / 'package-pins.tsv').read_text().splitlines())
    assert pins['mathlib'] == request['mathlib_commit']

    controls = []
    for source_path in [request_path,
            'verification/erdos1052/session-a0bd/endpoints/development/check.py',
            '.github/workflows/erdos1052-endpoint-development-a0bd.yml']:
        raw = frozen(source_path)
        dest = HERE / 'frozen' / source_path
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(raw)
        controls.append({'path': source_path, 'bytes': len(raw), 'sha256': sha(raw), 'git_blob': blob(raw)})
    assert controls[1]['sha256'] == '10033431f267a2e4f83354dfcbe8e8cb11738b2acd118a5aa71ef6d080984dde'

    source_rows = []
    assert len(request['candidates']) == 2
    for entry in request['candidates']:
        raw = (OUT / 'sources' / (entry['module'] + '.lean')).read_bytes()
        assert raw == frozen(entry['path'])
        assert sha(raw) == entry['sha256'] and blob(raw) == entry['git_blob']
        current = ROOT / 'lemmas/UnitaryEndpointA0bd' / (entry['module'] + '.lean')
        assert current.read_bytes() == raw
        forbidden = re.findall(r'\b(?:sorry|admit|axiom|unsafe|native_decide)\b', strip_comments(raw.decode()))
        assert forbidden == []
        source_rows.append(dict(entry, bytes=len(raw), frozen_commit_matches=True,
                                current_owned_copy_matches=True, forbidden_token_scan=[]))
    audit_raw = (OUT / 'sources/EndpointAuditA0bd.lean').read_bytes()
    assert sha(audit_raw) == request['type_audit']['sha256']
    assert audit_raw == frozen(request['type_audit']['path'])
    audit_text = audit_raw.decode()
    common = '∀ {n : ℕ}, Erdos1052.IsUnitaryPerfect n → (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53) → '
    expected = {
        'UnitaryEndpointExclusions.endpoint18_absent': common + '¬ 210817253377 ∣ n',
        'UnitaryEndpointExclusions.endpoint24_absent': common + '¬ 3453757685761 ∣ n',
        'UnitaryEndpointExclusions.excluded18': common + 'n.factorization 53 % (2 * (2 ^ 18 * 201051)) ≠ 2 ^ 18 * 201051',
        'UnitaryEndpointExclusions.excluded24': common + 'n.factorization 53 % (2 * (2 ^ 24 * 17155)) ≠ 2 ^ 24 * 17155',
        'UnitaryEndpointExclusions.multiplier18': common + '∀ {t : ℕ}, Odd t → n.factorization 53 = 2 ^ 18 * t → ¬ 201051 ∣ t',
        'UnitaryEndpointExclusions.multiplier24': common + '∀ {t : ℕ}, Odd t → n.factorization 53 = 2 ^ 24 * t → ¬ 17155 ∣ t',
        'UnitaryNextSeedBounds.lower18': common + '∀ {t q : ℕ}, n.factorization 53 = 2 ^ 18 * t → Odd t → q.Prime → q % (3 * 2 ^ (18 + 2)) = 1 → 53 ^ 2 ∣ q + 1 → q ∣ 53 ^ (2 ^ 18 * t) + 1 → 308017102849 ≤ q',
        'UnitaryNextSeedBounds.lower24': common + '∀ {t q : ℕ}, n.factorization 53 = 2 ^ 24 * t → Odd t → q.Prime → q % (3 * 2 ^ (24 + 2)) = 1 → 53 ^ 2 ∣ q + 1 → q ∣ 53 ^ (2 ^ 24 * t) + 1 → 49261395836929 ≤ q',
    }
    checks = re.findall(r'#check\s+\((.*?)\)\s*(?=#check|#print|\Z)', audit_text, re.S)
    assert len(checks) == 8
    for text, (name, typ) in zip(checks, expected.items()):
        assert norm(text) == norm(name + ':' + typ)
    assert list(expected) == request['audits']
    assert re.findall(r'^#print axioms (\S+)$', audit_text, re.M) == request['audits']

    commands = receipt['commands']
    assert [c['label'] for c in commands] == ['build-original-1052',
        'compile-UnitaryEndpointExclusions', 'compile-UnitaryNextSeedBounds', 'fresh-type-and-axiom-audit']
    assert [c['exit_code'] for c in commands] == [0, 0, 0, 1]
    assert commands[0]['argv'] == ['lake', 'build', 'FormalConjectures.ErdosProblems.«1052»']
    cwd = '/home/runner/work/math-work/math-work/formal'
    for row, entry in zip(commands[1:3], request['candidates']):
        name = entry['module']
        assert row['argv'] == ['lake', 'env', 'lean', '-j1', '-DElab.async=false', '--json',
            '-DwarningAsError=true', '-o', cwd + '/.lake/build/lib/lean/' + name + '.olean', name + '.lean']
        assert (OUT / (row['label'] + '.stdout')).read_bytes() == b''
        assert (OUT / (row['label'] + '.stderr')).read_bytes() == b''
    assert commands[3]['argv'] == ['lake', 'env', 'lean', '-j1', '-DElab.async=false',
        '-DwarningAsError=true', '--json', 'EndpointAuditA0bd.lean']
    log = (HERE / 'job.log').read_text()
    for row in commands:
        assert row['cwd'] == cwd
        assert json.dumps(row) in log
        for suffix in ['stdout', 'stderr']:
            assert filehash(OUT / (row['label'] + '.' + suffix)) == row[suffix + '_sha256']
    assert (OUT / 'fresh-type-and-axiom-audit.stderr').read_bytes() == b''
    diagnostics = [json.loads(line) for line in (OUT / 'fresh-type-and-axiom-audit.stdout').read_text().splitlines() if line]
    errors = [m for m in diagnostics if m['severity'] == 'error']
    assert len(diagnostics) == 17 and len(errors) == 1
    assert not [m for m in diagnostics if m['severity'] == 'warning']
    error = errors[0]
    assert error['kind'] == 'linter.style.moduleDocstring'
    assert error['fileName'] == 'EndpointAuditA0bd.lean' and error['pos'] == {'column': 0, 'line': 12}
    assert 'This file has no module docstring' in error['data']
    infos = [m for m in diagnostics if m['severity'] == 'information']
    assert len(infos) == 16
    assert all(name + ' :' in m['data'] for name, m in zip(expected, infos[:8]))
    axiom_rows = {}
    for m in infos[8:]:
        match = re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]*)\]", m['data'])
        assert match is not None and match[1] not in axiom_rows
        axiom_rows[match[1]] = sorted(x.strip() for x in match[2].split(','))
        assert axiom_rows[match[1]] == ['Classical.choice', 'Quot.sound', 'propext']
    assert list(axiom_rows) == request['audits']

    # Rehash the original archive and all source/object bytes without copying any large binary.
    assert PRIOR_ZIP.stat().st_size == 70203544 and filehash(PRIOR_ZIP) == PRIOR_ZIP_SHA
    with zipfile.ZipFile(PRIOR_ZIP) as z:
        prior_raw = z.read('receipt.json')
        assert sha(prior_raw) == request['prior_receipt_sha256']
        assert prior_raw == (BASE / 'second-run/artifact/receipt.json').read_bytes()
        prior = json.loads(prior_raw)
        assert prior['heads']['evidence'] == request['prior_source_commit']
        assert prior['heads']['formal'] == request['formal_commit']
        assert prior['heads']['mathlib'] == request['mathlib_commit']
        assert len(prior['commands']) == 30
        assert [c['exit_code'] for c in prior['commands']] == [0] * 29 + [1]
        assert prior['commands'][-1]['label'] == 'compile-UnitaryEndpointExclusions'
        dependencies = request['dependencies']
        assert len(dependencies) == 28
        assert [d['module'] for d in dependencies] == [s['module'] for s in prior['sources'][:28]]
        dep_rows = []
        for d, p in zip(dependencies, prior['sources'][:28]):
            assert all(d[k] == p[k] for k in d)
            raw = z.read('sources/' + d['module'].replace('.', '/') + '.lean')
            assert sha(raw) == d['sha256'] and blob(raw) == d['git_blob']
            dep_rows.append({'module': d['module'], 'bytes': len(raw), 'sha256': sha(raw), 'git_blob': blob(raw)})
        tarinfo = z.getinfo('native-objects.tar.gz')
        assert tarinfo.file_size == prior['object_archive']['bytes'] == 71376657
        with z.open(tarinfo) as stream:
            tar_sha = hashlib.file_digest(stream, 'sha256').hexdigest()
        assert tar_sha == prior['object_archive']['sha256'] == request['prior_archive_sha256']
        expected_objects = {r['path']: r for r in prior['objects']}
        reused = {r['path']: r for r in receipt['reused_objects']}
        assert len(expected_objects) == len(prior['objects']) == len(reused) == len(receipt['reused_objects']) == 60
        assert expected_objects == reused
        bases = {d['module'].replace('.', '/') + '.olean' for d in dependencies}
        assert len(bases) == 28 and bases <= set(reused)
        assert all(any(path == b or path.startswith(b + '.') for b in bases) for path in reused)
        seen = set()
        verified_objects = []
        with z.open(tarinfo) as stream, tarfile.open(fileobj=stream, mode='r|gz') as archive:
            for member in archive:
                assert member.isfile() and safe(member.name) and member.name not in seen
                seen.add(member.name)
                expected_object = expected_objects[member.name]
                source = archive.extractfile(member)
                digest = hashlib.file_digest(source, 'sha256').hexdigest()
                assert member.size == expected_object['bytes'] and digest == expected_object['sha256']
                verified_objects.append(expected_object)
        assert seen == set(expected_objects)
        assert 'SuccessorExclusions.olean.private' in seen

    review = {
        'schema': 'e1052-endpoint-development-round2-independent-review-v1',
        'reviewer': '/root/audit_swarm', 'session': request['session'],
        'outcome': 'AUTHENTICATED_DEVELOPMENT_FAILURE_AUDIT_DOCSTRING_ONLY',
        'full_endpoint_acceptance': False, 'official_stock_verdict': None,
        'independent_leanchecker_run': False, 'independent_local_lean_execution': False,
        'registered_parent_closed': False,
        'source_commit': HEAD, 'run_id': RUN, 'job_id': JOB, 'artifact_id': ARTIFACT,
        'run_url': run['html_url'], 'job_url': job['html_url'],
        'primary_api_urls': [
            f'https://api.github.com/repos/tharunekam/math-work/actions/runs/{RUN}',
            f'https://api.github.com/repos/tharunekam/math-work/actions/runs/{RUN}/jobs?filter=all&per_page=100',
            f'https://api.github.com/repos/tharunekam/math-work/actions/runs/{RUN}/artifacts'],
        'artifact': {'bytes': 21260, 'sha256': ZIP_SHA, 'member_count': 18,
                     'zip_crc_passed': True, 'all_extracted_bytes_match': True},
        'frozen_controls': controls,
        'request_sha256': sha(request_bytes), 'receipt_sha256': filehash(OUT / 'receipt.json'),
        'candidate_sources': source_rows,
        'type_audit': {'path': request['type_audit']['path'], 'sha256': sha(audit_raw),
            'expected_type_ascriptions': expected, 'type_ascription_count': 8,
            'information_type_reports': [m['data'] for m in infos[:8]],
            'observed_axiom_reports': axiom_rows,
            'receipt_axiom_field_empty_because_exit_gate_failed': True},
        'commands': commands, 'three_preceding_commands_exit_zero': True,
        'both_candidate_compiles_stdout_stderr_empty': True,
        'audit_only_error': error,
        'audit_information_count': 16, 'audit_warning_count': 0,
        'toolchain': {'formal_commit': request['formal_commit'], 'mathlib_commit': request['mathlib_commit'],
            'lean_commit': request['lean_commit'], 'lean_toolchain': request['lean_toolchain'],
            'lean_version': lean_version, 'setup_exit': 0, 'package_pins': pins,
            'prior_lean_binary_sha256': prior['binaries']['lean']['sha256']},
        'dependency_evidence': {
            'prior_run_id': request['prior_run_id'], 'prior_artifact_id': request['prior_artifact_id'],
            'prior_source_commit': request['prior_source_commit'],
            'prior_zip_bytes': 70203544, 'prior_zip_sha256': PRIOR_ZIP_SHA,
            'prior_receipt_sha256': sha(prior_raw),
            'prior_native_archive_bytes': 71376657, 'prior_native_archive_sha256': tar_sha,
            'source_count': len(dep_rows), 'source_bytes_independently_rehashed': dep_rows,
            'object_count': len(verified_objects), 'base_object_count': 28, 'companion_object_count': 32,
            'objects_independently_streamed_and_rehashed': verified_objects,
            'reused_object_manifest_exact_match': True, 'import_all_private_companion_present': True,
            'runtime_restoration_evidence': 'Frozen driver validates all object hashes before any command; matching hosted receipt lists 60 restored objects. Runtime restoration itself was not independently observed.'},
        'limitations': [
            'This is a development run reusing authenticated dependency objects, not the full clean 30-module gate.',
            'The audit exits 1 because of its missing module docstring. The receipt correctly reports failed, despite all eight type ascriptions and standard-only axiom messages appearing.',
            'No independent leanchecker command executes in this driver, and no endpoint acceptance or registered-parent completion is claimed.',
            'Source, metadata, diagnostics, and prior object bytes were independently authenticated; the hosted Lean commands were not rerun locally.'],
        'next_step': 'Root repairs only the audit documentation comment, rebinds final controls, and runs the complete fresh endpoint gate.'
    }
    (HERE / 'review.json').write_text(json.dumps(review, indent=2, ensure_ascii=False) + '\n')
    files = []
    for path in sorted(HERE.rglob('*')):
        if path.is_file() and path.name != 'evidence-file-manifest.json':
            files.append({'path': str(path.relative_to(HERE)), 'bytes': path.stat().st_size, 'sha256': filehash(path)})
    (HERE / 'evidence-file-manifest.json').write_text(json.dumps({'files': files}, indent=2) + '\n')
    print(json.dumps({'outcome': review['outcome'], 'review_bytes': (HERE / 'review.json').stat().st_size,
        'review_sha256': filehash(HERE / 'review.json'), 'manifest_sha256': filehash(HERE / 'evidence-file-manifest.json'),
        'sources': len(source_rows), 'dependencies': len(dep_rows), 'objects': len(verified_objects),
        'commands_exit_codes': [c['exit_code'] for c in commands], 'expected_types': len(expected), 'axiom_reports': len(axiom_rows)}))

if __name__ == '__main__':
    main()
