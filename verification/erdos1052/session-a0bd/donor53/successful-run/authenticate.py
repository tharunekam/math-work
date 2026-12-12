#!/usr/bin/env python3
"""Independent source, command, type, axiom and artifact review for donor53."""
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
COMMIT = '82ec86be8eadc9f5cdccd22d2ec7547b2141853d'
PREVIOUS = '24ef0d3bc2bb1402721d4a5809f44455bf556b08'
RUN, JOB, ARTIFACT = 48908490804, 150417486725, 16587636922
DIGEST = '42511d8520d5d7f4d3b8d1f1bafb21a4fba8fd89cfd6957c97181d6c03e58a0f'
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
EXPECTED_MODULES = ['DonorBalance5f75', 'DonorDivisorA0bd', 'DonorPrimeUniquenessA0bd',
    'OddPowerQuotientA0bd', 'DonorMultiplicityA0bd', 'DonorOrderA0bd', 'DonorCofactorA0bd',
    'DonorNormalFormA0bd', 'ModThreeElementary', 'Binary26Supplier', 'DonorBinary53A0bd',
    'Donor53ApplicationA0bd']
EXPECTED_TYPES = ['DonorDivisorA0bd.divisor_dichotomy', 'DonorDivisorA0bd.donor_not_two_mod_three',
    'DonorPrimeUniquenessA0bd.common_divisor_dvd_three', 'DonorPrimeUniquenessA0bd.prime_indices_eq',
    'DonorPrimeUniquenessA0bd.exceptional_prime_divisor_unique', 'OddPowerQuotientA0bd.odd_power_factor_sum',
    'OddPowerQuotientA0bd.odd_power_factor', 'OddPowerQuotientA0bd.quotient_cast_of_dvd',
    'OddPowerQuotientA0bd.quotient_mod_of_dvd', 'OddPowerQuotientA0bd.prime_two_mod_three',
    'DonorMultiplicityA0bd.exceptional_prime_square_not_dvd', 'DonorOrderA0bd.order_eq_twice_prime',
    'DonorCofactorA0bd.cofactor_restriction', 'DonorNormalFormA0bd.odd_exponent_normal_form',
    'DonorBinary53A0bd.no_binary_donor_53', 'Donor53ApplicationA0bd.admissible_exponents_eq_empty',
    'Donor53ApplicationA0bd.canonical_H2_q53']
EXPECTED_AXIOMS = ['DonorBalance5f75.exceptional_prime'] + EXPECTED_TYPES[:14] + [
    'DonorBalance5f75.nine_not_dvd_balance', 'Binary26Supplier.forced_pair'] + EXPECTED_TYPES[14:]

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

def examples(text):
    starts = [m.start() for m in re.finditer(r'^example\b', text, re.M)]
    end = text.index('\n#check', starts[-1])
    return [text[a:b].strip() for a, b in zip(starts, starts[1:] + [end])]

def strip_comments(text):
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

def main():
    run = json.loads((HERE / 'raw-run.json').read_bytes())
    jobs = json.loads((HERE / 'raw-jobs.json').read_bytes())
    artifacts = json.loads((HERE / 'raw-artifacts.json').read_bytes())
    assert (run['id'], run['head_sha'], run['run_attempt'], run['status'], run['conclusion']) == (
        RUN, COMMIT, 1, 'completed', 'success')
    assert run['path'] == '.github/workflows/erdos1052-donor-a0bd.yml' and run['event'] == 'push'
    assert run['head_branch'] == 'swarm/problem-Erdos1052.erdos_1052'
    assert run['repository']['full_name'] == run['head_repository']['full_name'] == 'tharunekam/math-work'
    assert jobs['total_count'] == artifacts['total_count'] == 1
    assert len(jobs['jobs']) == len(artifacts['artifacts']) == 1
    job, artifact = jobs['jobs'][0], artifacts['artifacts'][0]
    assert (job['id'], job['run_id'], job['head_sha'], job['run_attempt'], job['status'], job['conclusion']) == (
        JOB, RUN, COMMIT, 1, 'completed', 'success')
    assert all(s['status'] == 'completed' and s['conclusion'] == 'success' for s in job['steps'])
    assert {'Authenticate and install exact checker environment',
        'Compile exact sources and independently import their theorem types',
        'Preserve original sources, commands and receipts'} <= {s['name'] for s in job['steps']}
    assert artifact['id'] == ARTIFACT and not artifact['expired']
    assert artifact['name'] == f'erdos1052-donor-a0bd-{RUN}-1'
    assert artifact['size_in_bytes'] == 36726 and artifact['digest'] == 'sha256:' + DIGEST
    assert artifact['workflow_run']['id'] == RUN and artifact['workflow_run']['head_sha'] == COMMIT
    assert artifact['workflow_run']['repository_id'] == run['repository']['id'] == 1481102258
    zip_raw = (HERE / 'artifact.zip').read_bytes()
    assert len(zip_raw) == 36726 and sha(zip_raw) == DIGEST
    z = zipfile.ZipFile(HERE / 'artifact.zip')
    assert z.testzip() is None
    expected_members = {'cache.log', 'commands.json', 'evidence-commit.txt', 'lean-version.txt',
        'receipt.json', 'package-pins.tsv', 'request.json', 'setup.exit', 'setup.log'}
    for name in EXPECTED_MODULES + ['fresh-import-type-and-axiom-audit']:
        expected_members |= {name + '.stdout', name + '.stderr'}
    expected_members |= {'sources/' + name + '.lean' for name in EXPECTED_MODULES + ['DonorAuditA0bd']}
    assert len(z.namelist()) == len(set(z.namelist())) == 48 and set(z.namelist()) == expected_members
    members = []
    for info in z.infolist():
        assert not PurePosixPath(info.filename).is_absolute() and '..' not in PurePosixPath(info.filename).parts
        assert '\\' not in info.filename and not info.is_dir()
        raw = z.read(info)
        assert raw == (HERE / 'artifact' / info.filename).read_bytes()
        members.append({'path': info.filename, 'bytes': len(raw), 'sha256': sha(raw), 'crc32': f'{info.CRC:08x}'})
    request_raw = z.read('request.json')
    request, receipt, commands = json.loads(request_raw), json.loads(z.read('receipt.json')), json.loads(z.read('commands.json'))
    assert request_raw == frozen('verification/erdos1052/session-a0bd/donor/request.json')
    assert sha(request_raw) == receipt['request_sha256'] == 'a5e220398019b2809b4f115e3f4a267c2d8eff5a6fd281a9eccdb78a8320e3fd'
    assert request['claim_commit'] == '211c99ded319dcfa94ecc2783e677120e5fe8a41'
    subprocess.run(['git', 'merge-base', '--is-ancestor', request['claim_commit'], COMMIT], cwd=ROOT, check=True)
    assert receipt['evidence_commit'] == z.read('evidence-commit.txt').decode().strip() == COMMIT
    assert request['formal_commit'] == receipt['formal_commit'] == '9097e2f90e66d2f6244209cb1c07f7120d17ec53'
    assert request['mathlib_commit'] == receipt['mathlib_commit'] == '0df444a360eaa60ab8c11dca51a86af692955474'
    assert request['lean_toolchain'] == 'leanprover/lean4:v4.33.1'
    assert request['lean_commit'] == '819816b2e0a3bf405af45ae5c7af2491d8f5bee6'
    version = z.read('lean-version.txt').decode().strip()
    assert version == receipt['lean_version'] == 'Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)'
    assert z.read('setup.exit').strip() == b'0'
    manifest = (ROOT / 'verification/erdos1052/session-a0bd/donor-normal-form/successful-run/frozen-controls/formal-lake-manifest.json').read_bytes()
    assert sha(manifest) == 'c8ffc0d59f492007162fe54c68396e4b9f2f305fcf69210a7fbaf0b18fcd8cd9'
    pins = [line.split('\t') for line in z.read('package-pins.tsv').decode().splitlines()]
    assert pins == [[p['name'], p['rev']] for p in json.loads(manifest)['packages']]
    preserve(HERE / 'frozen-controls/formal-lake-manifest.json', manifest)
    setup = z.read('setup.log').decode()
    assert 'formal/lake-manifest.json: OK' in setup
    assert 'evidence/cleanup/issue84-divisor-density-proof-review/checker/elan-init.sh: OK' in setup
    assert version in setup

    modules = request['modules']
    assert [e['module'] for e in modules] == EXPECTED_MODULES
    assert len(receipt['sources']) == 12
    sources = []
    for i, (entry, record) in enumerate(zip(modules, receipt['sources'])):
        name = entry['module']
        raw = z.read('sources/' + name + '.lean')
        assert sha(raw) == entry['sha256'] and blob(raw) == entry['git_blob']
        assert raw == frozen(entry['path'])
        assert all(record[k] == v for k, v in entry.items()) and record['bytes'] == len(raw)
        assert re.fullmatch('[0-9a-f]{64}', record['olean_sha256'])
        code = strip_comments(raw.decode())
        assert not re.findall(r'\b(?:sorry|admit|axiom|unsafe|native_decide|skipKernelTC|sorryAx)\b', code)
        imports = re.findall(r'^(?:public\s+)?import\s+(\S+)', code, re.M)
        assert all(imp.startswith(('Mathlib.', 'Init.')) or imp == 'Init' or imp in EXPECTED_MODULES[:i] for imp in imports)
        sources.append(dict(entry, bytes=len(raw), matches_frozen_git=True,
            imports=imports, forbidden_code_tokens=[], reported_olean_sha256=record['olean_sha256'],
            object_bytes_archived=False))
    assert modules[-2]['sha256'] == '0a82d33a3d6c59db7779388ffa736b4e272b1bb6ad40fb748c9eb55dc574c614'
    assert modules[-2]['git_blob'] == 'eaa90ea056b311c67bd9de06189d43b0edd75c05'
    assert modules[-1]['sha256'] == '139926314fcfa2eff06709429a188c0cee67ddb79d176087f5c1eb0459ddbb6e'
    assert commands == receipt['commands'] and len(commands) == 13
    cwd = '/home/runner/work/math-work/math-work/formal'
    log_commands = []
    for line in (HERE / 'job.log').read_text().splitlines():
        match = re.search(r'\{"label":.*\}$', line)
        if match:
            row = json.loads(match[0])
            if 'argv' in row:
                log_commands.append(row)
    assert log_commands == commands
    for i, command in enumerate(commands):
        module = EXPECTED_MODULES[i] if i < 12 else None
        label = module or 'fresh-import-type-and-axiom-audit'
        argv = ['lake', 'env', 'lean', '-j1', '-DwarningAsError=true', '--json']
        argv += ['-o', cwd + '/.lake/build/lib/lean/' + module + '.olean', module + '.lean'] if module else ['DonorAuditA0bd.lean']
        assert command['label'] == label and command['argv'] == argv and command['cwd'] == cwd
        assert command['exit_code'] == 0 and command['elapsed_seconds'] >= 0
        stdout, stderr = z.read(label + '.stdout'), z.read(label + '.stderr')
        assert sha(stdout) == command['stdout_sha256'] and sha(stderr) == command['stderr_sha256']
        assert stderr == b''
        if module:
            assert stdout == b''

    audit_raw = z.read('sources/DonorAuditA0bd.lean')
    assert sha(audit_raw) == request['type_audit']['sha256'] == '229e32de6d6f99202f2dd53feb13ade12e15d7d369727590dad5d9dd1bbb74cb'
    assert audit_raw == frozen(request['type_audit']['path'])
    audit = audit_raw.decode()
    blocks = examples(audit)
    assert len(blocks) == 17
    assert re.findall(r'^#check @(\S+)', audit, re.M) == EXPECTED_TYPES
    assert re.findall(r'^#print axioms (\S+)', audit, re.M) == request['audits'] == EXPECTED_AXIOMS
    previous_audit = (ROOT / 'verification/erdos1052/session-a0bd/donor-normal-form/successful-run/artifact/sources/DonorAuditA0bd.lean').read_text()
    assert list(map(norm, blocks[:14])) == list(map(norm, examples(previous_audit)))
    applications = re.findall(r'\n  ((?:Donor|OddPowerQuotient)[A-Za-z0-9_]*\.[A-Za-z0-9_]+)\b', audit)
    assert applications == EXPECTED_TYPES
    messages = [json.loads(line) for line in z.read('fresh-import-type-and-axiom-audit.stdout').decode().splitlines() if line]
    assert len(messages) == 37 and all(m['severity'] == 'information' for m in messages)
    checked_types, axioms = {}, {}
    for message in messages:
        data = message['data']
        printed_type = re.match(r'@?([A-Za-z0-9_.]+) : ', data)
        if printed_type and printed_type[1] in EXPECTED_TYPES:
            name = printed_type[1]
            assert name not in checked_types and ' : ' in data
            checked_types[name] = data
        else:
            match = re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]*)\]", data)
            empty = re.fullmatch(r"'([^']+)' does not depend on any axioms", data)
            assert match or empty
            name = (match or empty)[1]
            assert name not in axioms
            axioms[name] = sorted(x.strip() for x in match[2].split(',') if x.strip()) if match else []
            assert set(axioms[name]) <= ALLOWED
    assert list(checked_types) == EXPECTED_TYPES and list(axioms) == EXPECTED_AXIOMS
    assert axioms == receipt['axioms']
    assert axioms['Binary26Supplier.forced_pair'] == ['Quot.sound', 'propext']
    assert receipt['all_commands_exit_zero'] is True and receipt['success'] is True
    assert receipt['warnings'] == [] and receipt['official_stock_verdict'] is None
    assert receipt['independent_leanchecker_run'] is False
    assert not any(any('leanchecker' in a for a in c['argv']) for c in commands)

    canonical = (HERE / 'frozen-controls/canonical-R4.lean').read_bytes()
    assert len(canonical) == 166333 and sha(canonical) == 'e288bbf880310e87d97753dc35d3319d86d72d9e94e1ef35585c4d736e4e7187'
    assert blob(canonical) == 'f7e1afa1db209db34aa8dbc480226de513d3d223'
    original = canonical.decode().split('def H2 : Prop :=\n', 1)[1].split('\n\nsection Helpers', 1)[0]
    specialized = re.sub(r'\bq\b', '53', original.replace('∀ q k k₀ j', '∀ k k₀ j', 1)).replace('53.Prime', '(53 : ℕ).Prime')
    application = z.read('sources/Donor53ApplicationA0bd.lean').decode()
    actual_type = application.split('theorem canonical_H2_q53 :\n', 1)[1].split(' := by', 1)[0]
    assert norm(specialized) == norm(actual_type)
    expected_type = re.search(r'example\s*:\s*(.*?)\s*:=\s*\n  Donor53ApplicationA0bd.canonical_H2_q53', audit, re.S)[1]
    assert norm(expected_type) == norm(specialized)
    set_type = specialized[specialized.rindex('{a : ℕ |'):-len('.Finite')]
    empty_type = application.split('theorem admissible_exponents_eq_empty (k₀ j : ℕ) (T : Finset ℕ) :\n', 1)[1].split(' := by', 1)[0]
    assert norm(empty_type) == norm(set_type + ' = ∅')
    assert norm(blocks[15].split(':=', 1)[0]) == norm('example (k₀ j : ℕ) (T : Finset ℕ) : ' + set_type + ' = ∅ ')
    new_core = z.read('sources/DonorBinary53A0bd.lean')
    old_core = frozen(modules[-2]['path'], PREVIOUS)
    assert old_core.replace(b'import Mathlib.Tactic.NormNum\n', b'import Mathlib.Tactic.NormNum\nimport Mathlib.Tactic.NormNum.Prime\n', 1).replace(
        b"component_prime_mem S pr bal (by decide) (by decide) (by decide) endpoint'",
        b"component_prime_mem S pr bal (by norm_num : Nat.Prime 1613) (by decide) (by decide) endpoint'", 1) == new_core
    for entry in modules:
        if entry['module'] != 'DonorBinary53A0bd':
            assert frozen(entry['path'], PREVIOUS) == frozen(entry['path'])
    control_paths = ['verification/erdos1052/session-a0bd/donor/request.json',
        'verification/erdos1052/session-a0bd/donor/check.py', '.github/workflows/erdos1052-donor-a0bd.yml', request['type_audit']['path']]
    controls = []
    for path in control_paths:
        raw = frozen(path)
        if path != control_paths[0]:
            assert frozen(path, PREVIOUS) == raw
        preserve(HERE / 'frozen-controls' / Path(path).name, raw)
        controls.append({'path': path, 'bytes': len(raw), 'sha256': sha(raw), 'git_blob': blob(raw)})
    prime_rows = json.loads((HERE / 'frozen-controls/prime-extension-primary-sources.json').read_bytes())
    for row in prime_rows:
        raw = (HERE / 'frozen-controls' / row['archive_path']).read_bytes()
        assert len(raw) == row['bytes'] and sha(raw) == row['sha256'] and blob(raw) == row['git_blob']
    prime = (HERE / 'frozen-controls/Mathlib-NormNum-Prime.lean').read_text()
    assert '@[norm_num Nat.Prime _]' in prime and 'evalNatPrime' in prime
    assert 'Mathlib.Tactic.NormNum.Prime' not in (HERE / 'frozen-controls/Mathlib-NormNum.lean').read_text()
    old_zip = (SCOPE / 'second-run/artifact.zip').read_bytes()
    assert len(old_zip) == 26687 and sha(old_zip) == '04f794f40d87f116309eb0ef6db8a23ae04b72486e9cafcbf0a0af3f131969cf'
    with zipfile.ZipFile(SCOPE / 'second-run/artifact.zip') as previous_zip:
        assert previous_zip.testzip() is None and previous_zip.read('sources/DonorBinary53A0bd.lean') == old_core

    review = {
        'schema': 'e1052-donor53-independent-success-authentication-v1', 'reviewer': '/root/audit_swarm',
        'session': request['session'], 'reviewed_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
        'status': 'PASS_STRICT_COMPILATION_EXACT_TYPES_STANDARD_AXIOMS',
        'scope': 'No binary donor at q=53; exact canonical admissible-exponent set empty; exact expanded canonical H2 specialized to q=53.',
        'source_commit': COMMIT, 'claim_commit': request['claim_commit'],
        'github': {'run_id': RUN, 'job_id': JOB, 'attempt': 1, 'run_url': run['html_url'], 'job_url': job['html_url'],
            'run_conclusion': 'success', 'job_conclusion': 'success', 'completed_at': job['completed_at'],
            'all_recorded_steps_succeeded': True, 'raw_unprojected_metadata_preserved': True},
        'artifact': {'id': ARTIFACT, 'name': artifact['name'], 'bytes': 36726, 'sha256': DIGEST,
            'matches_github_digest': True, 'zip_crc_checked': True, 'member_count': 48,
            'exact_member_set_checked': True, 'members': members},
        'source_authentication': {'request_sha256': sha(request_raw), 'receipt_sha256': sha(z.read('receipt.json')),
            'all_12_full_sources_match_frozen_git_request_and_receipt': True, 'sources': sources,
            'frozen_control_files': controls, 'forbidden_code_tokens': []},
        'runtime': {'formal_commit': request['formal_commit'], 'mathlib_commit': request['mathlib_commit'],
            'lean_commit': request['lean_commit'], 'lean_toolchain': request['lean_toolchain'],
            'lean_version': version, 'setup_exit': 0, 'manifest_sha256': sha(manifest),
            'all_9_package_pins_match_original_manifest': True, 'package_pins': pins},
        'compilation': {'strict_module_compiles': 12, 'fresh_import_audits': 1, 'commands': commands,
            'all_13_commands_exit_zero': True, 'all_26_stream_hashes_recomputed': True,
            'all_module_stdout_stderr_empty': True, 'audit_stderr_empty': True,
            'job_log_command_records_equal_artifact_commands': True},
        'type_and_axiom_audit': {'sha256': sha(audit_raw), 'explicit_examples': 17, 'check_commands': 17,
            'named_axiom_reports': 20, 'total_messages': 37, 'all_message_severities_information': True,
            'first_14_expected_examples_unchanged_from_prior_verified_normal_form': True,
            'printed_types': checked_types, 'actual_axiom_sets': axioms, 'allowed_axioms': sorted(ALLOWED),
            'all_actual_axioms_standard_only': True,
            'two_axiom_report': 'Binary26Supplier.forced_pair uses propext and Quot.sound; the other 19 reports use all three standard axioms.'},
        'canonical_specialization': {'repository': 'lefttosolve2/open-math-agents',
            'commit': 'a158fdfcf8ef144ef4f1023e978ccc86233e8d9a',
            'path': 'reductions/Erdos1052.erdos_1052.R2.H2.R1.H2.R4.lean',
            'git_blob': blob(canonical), 'sha256': sha(canonical), 'bytes': len(canonical),
            'full_source_preserved': True, 'mechanical_q53_substitution_matches_full_public_type': True,
            'mechanical_q53_substitution_matches_successful_explicit_example': True,
            'empty_set_theorem_retains_entire_canonical_conclusion_set': True,
            'all_original_hypotheses_lets_weight_branches_and_filters_retained': True,
            'canonical_reduction_import_rebuilt': False},
        'mathematical_review': {'balance_hypotheses': 'Arbitrary a,j,b and finite prime support S, with the exact original balance at q=53; no oddness, positivity or support bound added.',
            'argument': 'The forced-pair theorem produces divisors 5 and 1613 of the binary component. Primality and the balance put both distinct primes in S. Their successor factors each contribute a factor of 3, contradicting the existing exact-balance nine-not-divides lemma. This makes the complete original q=53 admissible set empty, hence finite.',
            'attributions_preserved': True, 'signature_changes': []},
        'repair': {'failed_source': PREVIOUS, 'failed_run': 48907805887, 'failed_job': 150415150362,
            'failed_artifact': 16586569292, 'failed_zip_sha256': sha(old_zip),
            'exact_diff': ['Add Mathlib.Tactic.NormNum.Prime import.', 'Replace only the 1613 primality decide argument with typed norm_num.'],
            'other_11_sources_unchanged': True, 'checker_workflow_expected_audit_unchanged': True,
            'resource_limits_unchanged': True, 'pinned_primary_sources': prime_rows,
            'both_prior_failures_preserved': True},
        'limitations': {'independent_leanchecker_run': False, 'object_bytes_archived': False,
            'object_hashes': 'Twelve olean hashes are reported by the authenticated driver; no unavailable object bytes were independently rehashed.',
            'local_lean_execution': False, 'official_stock_verdict': None,
            'general_registered_H2_proved': False, 'erdos1052_root_proved': False,
            'upstream_submission_or_merge_claimed': False},
        'blockers': [], 'review_script_sha256': sha(Path(__file__).read_bytes())
    }
    (HERE / 'review.json').write_text(json.dumps(review, indent=2, ensure_ascii=False) + '\n')
    rows = []
    for path in sorted(HERE.rglob('*')):
        if path.is_file() and path.name != 'evidence-file-manifest.json':
            raw = path.read_bytes()
            rows.append({'path': str(path.relative_to(HERE)), 'bytes': len(raw), 'sha256': sha(raw)})
    (HERE / 'evidence-file-manifest.json').write_text(json.dumps({'files': rows}, indent=2) + '\n')
    print(json.dumps({'status': review['status'], 'review_bytes': (HERE / 'review.json').stat().st_size,
        'review_sha256': sha((HERE / 'review.json').read_bytes()),
        'manifest_sha256': sha((HERE / 'evidence-file-manifest.json').read_bytes()),
        'sources': 12, 'commands': 13, 'explicit_types': 17, 'axiom_reports': 20,
        'independent_leanchecker_run': False, 'blockers': []}))

if __name__ == '__main__':
    main()
