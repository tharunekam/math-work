#!/usr/bin/env python3
"""Authenticate donor53's second failed run without implying unexecuted checks passed."""
from pathlib import Path, PurePosixPath
import datetime
import hashlib
import json
import re
import subprocess
import zipfile

HERE = Path(__file__).resolve().parent
SCOPE = HERE.parent
ROOT = SCOPE.parents[3]
COMMIT = '24ef0d3bc2bb1402721d4a5809f44455bf556b08'
PREVIOUS = '77db2a19d96aae8ad2a4a8eb5b337e7832423080'
RUN, JOB, ARTIFACT = 48907805887, 150415150362, 16586569292
DIGEST = '04f794f40d87f116309eb0ef6db8a23ae04b72486e9cafcbf0a0af3f131969cf'

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def blob(raw):
    return hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()

def frozen(path, commit=COMMIT):
    return subprocess.check_output(['git', 'show', commit + ':' + path], cwd=ROOT)

def preserve(path, raw):
    path.parent.mkdir(parents=True, exist_ok=True)
    if path.exists():
        assert path.read_bytes() == raw, str(path)
    else:
        path.write_bytes(raw)

def norm(text):
    return re.sub(r'\s+', '', text)

def main():
    run = json.loads((HERE / 'raw-run.json').read_bytes())
    jobs = json.loads((HERE / 'raw-jobs.json').read_bytes())['jobs']
    artifacts = json.loads((HERE / 'raw-artifacts.json').read_bytes())['artifacts']
    assert (run['id'], run['head_sha'], run['run_attempt'], run['status'], run['conclusion']) == (
        RUN, COMMIT, 1, 'completed', 'failure')
    assert run['path'] == '.github/workflows/erdos1052-donor-a0bd.yml'
    assert run['repository']['full_name'] == run['head_repository']['full_name'] == 'tharunekam/math-work'
    assert len(jobs) == len(artifacts) == 1
    job, artifact = jobs[0], artifacts[0]
    assert (job['id'], job['run_id'], job['head_sha'], job['run_attempt'], job['status'], job['conclusion']) == (
        JOB, RUN, COMMIT, 1, 'completed', 'failure')
    steps = {s['name']: s for s in job['steps']}
    assert steps['Authenticate and install exact checker environment']['conclusion'] == 'success'
    assert steps['Compile exact sources and independently import their theorem types']['conclusion'] == 'failure'
    assert steps['Preserve original sources, commands and receipts']['conclusion'] == 'success'
    assert artifact['id'] == ARTIFACT and not artifact['expired']
    assert artifact['size_in_bytes'] == 26687 and artifact['digest'] == 'sha256:' + DIGEST
    assert artifact['workflow_run']['id'] == RUN and artifact['workflow_run']['head_sha'] == COMMIT
    raw_zip = (HERE / 'artifact.zip').read_bytes()
    assert len(raw_zip) == 26687 and sha(raw_zip) == DIGEST
    z = zipfile.ZipFile(HERE / 'artifact.zip')
    assert z.testzip() is None
    assert len(z.namelist()) == len(set(z.namelist())) == 41
    members = []
    for info in z.infolist():
        assert not PurePosixPath(info.filename).is_absolute() and '..' not in PurePosixPath(info.filename).parts
        assert '\\' not in info.filename and not info.is_dir()
        raw = z.read(info)
        assert raw == (HERE / 'artifact' / info.filename).read_bytes()
        members.append({'path': info.filename, 'bytes': len(raw), 'sha256': sha(raw), 'crc32': f'{info.CRC:08x}'})
    request_raw = z.read('request.json')
    request = json.loads(request_raw)
    assert request_raw == frozen('verification/erdos1052/session-a0bd/donor/request.json')
    assert sha(request_raw) == '7b14d3430c2df8f90218db256a04f499ac7225b27a92de0a2de9434347a06ea8'
    assert request['claim_commit'] == '211c99ded319dcfa94ecc2783e677120e5fe8a41'
    subprocess.run(['git', 'merge-base', '--is-ancestor', request['claim_commit'], COMMIT], cwd=ROOT, check=True)
    assert request['formal_commit'] == '9097e2f90e66d2f6244209cb1c07f7120d17ec53'
    assert request['mathlib_commit'] == '0df444a360eaa60ab8c11dca51a86af692955474'
    assert request['lean_toolchain'] == 'leanprover/lean4:v4.33.1'
    assert request['lean_commit'] == '819816b2e0a3bf405af45ae5c7af2491d8f5bee6'
    version = z.read('lean-version.txt').decode().strip()
    assert version == 'Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)'
    assert z.read('setup.exit').strip() == b'0'
    assert z.read('evidence-commit.txt').decode().strip() == COMMIT
    manifest = (ROOT / 'verification/erdos1052/session-a0bd/donor-normal-form/successful-run/frozen-controls/formal-lake-manifest.json').read_bytes()
    assert sha(manifest) == 'c8ffc0d59f492007162fe54c68396e4b9f2f305fcf69210a7fbaf0b18fcd8cd9'
    pins = [line.split('\t') for line in z.read('package-pins.tsv').decode().splitlines()]
    assert pins == [[p['name'], p['rev']] for p in json.loads(manifest)['packages']]
    preserve(HERE / 'frozen-controls/formal-lake-manifest.json', manifest)

    modules = request['modules']
    assert len(modules) == 12
    assert modules[-2]['module'] == 'DonorBinary53A0bd'
    assert modules[-1]['module'] == 'Donor53ApplicationA0bd'
    expected_members = {'cache.log', 'commands.json', 'evidence-commit.txt', 'lean-version.txt',
        'package-pins.tsv', 'request.json', 'setup.exit', 'setup.log'}
    for entry in modules[:11]:
        expected_members |= {entry['module'] + '.stdout', entry['module'] + '.stderr',
                             'sources/' + entry['module'] + '.lean'}
    assert set(z.namelist()) == expected_members
    sources = []
    for i, entry in enumerate(modules):
        raw = frozen(entry['path'])
        assert sha(raw) == entry['sha256'] and blob(raw) == entry['git_blob']
        archived = i < 11
        if archived:
            assert z.read('sources/' + entry['module'] + '.lean') == raw
        preserve(HERE / 'frozen-controls/sources' / (entry['module'] + '.lean'), raw)
        sources.append(dict(entry, bytes=len(raw), archived_by_run=archived,
                            preserved_from_frozen_git=True, compile_exit=0 if i < 10 else 1 if i == 10 else None))
    assert modules[-2]['sha256'] == 'bd55e86ca6f26e6b1a563f7d502827ab192ee35462c2bc8479be5194a5e14541'
    assert modules[-2]['git_blob'] == '648a50349b5ce542ff14a3c61a43f72a1fff3c5a'
    assert modules[-1]['sha256'] == '139926314fcfa2eff06709429a188c0cee67ddb79d176087f5c1eb0459ddbb6e'
    commands = json.loads(z.read('commands.json'))
    assert len(commands) == 11 and [r['exit_code'] for r in commands] == [0] * 10 + [1]
    cwd = '/home/runner/work/math-work/math-work/formal'
    log = (HERE / 'job.log').read_text()
    log_commands = []
    for line in log.splitlines():
        match = re.search(r'\{"label":.*\}$', line)
        if match:
            item = json.loads(match[0])
            if 'argv' in item:
                log_commands.append(item)
    assert log_commands == commands
    for i, (command, entry) in enumerate(zip(commands, modules)):
        name = entry['module']
        assert command['label'] == name and command['cwd'] == cwd
        assert command['argv'] == ['lake', 'env', 'lean', '-j1', '-DwarningAsError=true', '--json',
            '-o', cwd + '/.lake/build/lib/lean/' + name + '.olean', name + '.lean']
        stdout, stderr = z.read(name + '.stdout'), z.read(name + '.stderr')
        assert sha(stdout) == command['stdout_sha256'] and sha(stderr) == command['stderr_sha256']
        assert stderr == b''
        if i < 10:
            assert stdout == b''
    diagnostics = [json.loads(line) for line in z.read('DonorBinary53A0bd.stdout').decode().splitlines() if line]
    assert len(diagnostics) == 1
    failure = diagnostics[0]
    assert failure['severity'] == 'error' and failure['kind'] == 'runtime.maxRecDepth'
    assert failure['fileName'] == 'DonorBinary53A0bd.lean'
    assert failure['pos'] == {'column': 37, 'line': 56}
    assert failure['endPos'] == {'column': 43, 'line': 56}
    failed_source = z.read('sources/DonorBinary53A0bd.lean').decode()
    assert failed_source.splitlines()[55] == "    component_prime_mem S pr bal (by decide) (by decide) (by decide) endpoint'"

    control_paths = ['verification/erdos1052/session-a0bd/donor/request.json',
        'verification/erdos1052/session-a0bd/donor/check.py', '.github/workflows/erdos1052-donor-a0bd.yml',
        request['type_audit']['path']]
    controls = []
    for path in control_paths:
        raw = frozen(path)
        preserve(HERE / 'frozen-controls' / Path(path).name, raw)
        controls.append({'path': path, 'bytes': len(raw), 'sha256': sha(raw), 'git_blob': blob(raw)})
    audit_raw = frozen(request['type_audit']['path'])
    assert sha(audit_raw) == request['type_audit']['sha256'] == '229e32de6d6f99202f2dd53feb13ade12e15d7d369727590dad5d9dd1bbb74cb'
    audit = audit_raw.decode()
    assert len(re.findall(r'^example\b', audit, re.M)) == 17
    type_names = re.findall(r'^#check @(\S+)', audit, re.M)
    assert len(type_names) == len(set(type_names)) == 17
    assert re.findall(r'^#print axioms (\S+)', audit, re.M) == request['audits']
    assert len(request['audits']) == len(set(request['audits'])) == 20

    canonical = (HERE / 'frozen-controls/canonical-R4.lean').read_bytes()
    assert len(canonical) == 166333
    assert sha(canonical) == 'e288bbf880310e87d97753dc35d3319d86d72d9e94e1ef35585c4d736e4e7187'
    assert blob(canonical) == 'f7e1afa1db209db34aa8dbc480226de513d3d223'
    original = canonical.decode().split('def H2 : Prop :=\n', 1)[1].split('\n\nsection Helpers', 1)[0]
    specialized = re.sub(r'\bq\b', '53', original.replace('∀ q k k₀ j', '∀ k k₀ j', 1))
    specialized = specialized.replace('53.Prime', '(53 : ℕ).Prime')
    application = frozen(modules[-1]['path']).decode()
    actual_type = application.split('theorem canonical_H2_q53 :\n', 1)[1].split(' := by', 1)[0]
    assert norm(specialized) == norm(actual_type)
    expected_audit_type = re.search(r'example\s*:\s*(.*?)\s*:=\s*\n  Donor53ApplicationA0bd.canonical_H2_q53', audit, re.S)[1]
    assert norm(expected_audit_type) == norm(specialized)
    set_type = specialized[specialized.rindex('{a : ℕ |'):-len('.Finite')]
    empty_type = application.split('theorem admissible_exponents_eq_empty (k₀ j : ℕ) (T : Finset ℕ) :\n', 1)[1].split(' := by', 1)[0]
    assert norm(empty_type) == norm(set_type + ' = ∅')

    old_zip_raw = (SCOPE / 'first-run/artifact.zip').read_bytes()
    assert len(old_zip_raw) == 26181
    assert sha(old_zip_raw) == 'bd0b1d57df2c2625653821de7aa8860514689cd44dd195f1db2aa842e8aacc85'
    oldz = zipfile.ZipFile(SCOPE / 'first-run/artifact.zip')
    assert oldz.testzip() is None
    old_source = oldz.read('sources/DonorBinary53A0bd.lean')
    assert old_source.count(b'(by norm_num)') == 2
    assert old_source.replace(b'(by norm_num)', b'(by decide)') == failed_source.encode()
    for entry in modules[:10]:
        assert oldz.read('sources/' + entry['module'] + '.lean') == z.read('sources/' + entry['module'] + '.lean')
    assert frozen(modules[-1]['path'], PREVIOUS) == frozen(modules[-1]['path'])
    for path in control_paths[1:]:
        assert frozen(path, PREVIOUS) == frozen(path)

    review = {
        'schema': 'e1052-donor53-independent-failure-authentication-v1',
        'reviewer': '/root/audit_swarm', 'session': request['session'],
        'reviewed_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
        'status': 'AUTHENTICATED_FAILURE_CONCRETE_1613_PRIMALITY_RECURSION',
        'source_commit': COMMIT, 'claim_commit': request['claim_commit'],
        'github': {'run_id': RUN, 'job_id': JOB, 'artifact_id': ARTIFACT, 'attempt': 1,
            'run_conclusion': run['conclusion'], 'job_conclusion': job['conclusion'],
            'run_url': run['html_url'], 'job_url': job['html_url'],
            'raw_completed_metadata_preserved': True},
        'artifact': {'bytes': 26687, 'sha256': DIGEST, 'matches_github_digest': True,
            'member_count': 41, 'zip_crc_checked': True, 'exact_member_set_checked': True, 'members': members},
        'source_binding': {'request_sha256': sha(request_raw), 'frozen_control_files': controls,
            'all_12_frozen_sources_match_request': True, 'run_archived_source_count': 11,
            'sources': sources},
        'runtime': {'formal_commit': request['formal_commit'], 'mathlib_commit': request['mathlib_commit'],
            'lean_commit': request['lean_commit'], 'lean_toolchain': request['lean_toolchain'],
            'lean_version': version, 'setup_exit': 0, 'all_package_pins_match_original_manifest': True,
            'manifest_sha256': sha(manifest), 'package_pins': pins},
        'observed_commands': {'expected_on_success': 13, 'executed': 11, 'quiet_successes': 10,
            'failed_module': 'DonorBinary53A0bd', 'application_compile_executed': False,
            'fresh_audit_executed': False, 'commands': commands},
        'exact_failure': failure,
        'failure_source_line': failed_source.splitlines()[55],
        'failure_interpretation': 'The first decide on line 56 attempts Nat.Prime 1613 and exceeds Lean default recursion depth. The proof of Nat.Prime 5 no longer reports an error. No theorem-type or axiom audit was reached.',
        'static_expected_audit': {'expected_examples': 17, 'expected_type_checks': 17,
            'expected_named_axiom_reports': 20, 'actual_type_checks': 0, 'actual_axiom_reports': 0,
            'audit_source_sha256': sha(audit_raw), 'expected_type_names': type_names,
            'expected_axiom_names': request['audits'], 'compiled': False},
        'canonical_q53_type_binding': {'repository': 'lefttosolve2/open-math-agents',
            'commit': 'a158fdfcf8ef144ef4f1023e978ccc86233e8d9a',
            'path': 'reductions/Erdos1052.erdos_1052.R2.H2.R1.H2.R4.lean',
            'source_sha256': sha(canonical), 'git_blob': blob(canonical),
            'source_bytes': len(canonical), 'full_canonical_source_preserved': True,
            'mechanical_substitution_equals_entire_candidate_type': True,
            'mechanical_substitution_equals_frozen_expected_audit_type': True,
            'empty_set_lemma_keeps_entire_canonical_conclusion_set': True,
            'retains_all_outer_hypotheses_lets_weight_branches_filters': True,
            'binding_is_static_not_a_successful_compile': True},
        'repair_binding': {'prior_source_commit': PREVIOUS, 'prior_run': 48907269306,
            'prior_artifact': 16586668559, 'prior_artifact_sha256': sha(old_zip_raw),
            'exact_change': 'Precisely two (by norm_num) tactics became (by decide).',
            'other_ten_archived_sources_unchanged': True, 'application_unchanged': True,
            'checker_workflow_expected_audit_unchanged': True},
        'boundaries': {'scope_proved': False, 'application_proved': False,
            'general_registered_H2_proved': False, 'official_stock_verdict': None,
            'independent_leanchecker_run': False, 'object_bytes_archived': False,
            'local_lean_execution': False, 'success_receipt_present': False},
        'blockers': ['Nat.Prime 1613 concrete proof exceeds default recursion depth at line 56.'],
        'review_script_sha256': sha(Path(__file__).read_bytes())
    }
    (HERE / 'review.json').write_text(json.dumps(review, indent=2, ensure_ascii=False) + '\n')
    file_rows = []
    for path in sorted(HERE.rglob('*')):
        if path.is_file() and path.name != 'evidence-file-manifest.json':
            raw = path.read_bytes()
            file_rows.append({'path': str(path.relative_to(HERE)), 'bytes': len(raw), 'sha256': sha(raw)})
    (HERE / 'evidence-file-manifest.json').write_text(json.dumps({'files': file_rows}, indent=2) + '\n')
    print(json.dumps({'status': review['status'], 'review_bytes': (HERE / 'review.json').stat().st_size,
        'review_sha256': sha((HERE / 'review.json').read_bytes()),
        'manifest_sha256': sha((HERE / 'evidence-file-manifest.json').read_bytes()),
        'quiet_successes': 10, 'failure': failure['kind'], 'actual_types': 0, 'actual_axioms': 0}))

if __name__ == '__main__':
    main()
