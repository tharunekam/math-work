#!/usr/bin/env python3
"""Fresh hosted replay of one source-bound E107 residual shard.

The reviewed verifier is imported unchanged. Only its five filesystem globals
are rebound. This is finite research-component verification, not stock acceptance.
"""
from __future__ import annotations

import argparse
import datetime as dt
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import platform
import re
import resource
import subprocess
import traceback

SOURCE_PIN = '2c5ca191a5326ece13f334c262bce79f8d816863'
DRIVER_SHA = '7ab013d72fef6e782e060584d02b02fc6e5285552e45cc032106c6ca22cbb97a'
DRIVER_PATH = 'verification/e107-reduced-9538/session-3823/residual/verify.py'
WRAPPER_PATH = 'verification/e107-reduced-9538/session-3823/hosted/run-shard.py'
PLAN_PATH = 'verification/e107-reduced-9538/session-3823/hosted/plan.json'
WORKFLOW_PATH = '.github/workflows/e107-direct-bank-3823.yml'
EXCLUDED = {'E107SupportBatchA63900', 'E107SupportBatchA63937'}
ALLOWED_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}


def now():
    return dt.datetime.now(dt.timezone.utc).isoformat()


def sha(data):
    return hashlib.sha256(data).hexdigest()


def file_record(path):
    data = path.read_bytes()
    return {'path': str(path), 'bytes': len(data), 'sha256': sha(data)}


def write_json(path, data):
    temp = path.with_suffix(path.suffix + '.tmp')
    temp.write_text(json.dumps(data, indent=2) + '\n')
    temp.replace(path)


def git(repo, *args):
    return subprocess.check_output(['git', *args], cwd=repo)


def memory_snapshot():
    result = {'observed_utc': now(), 'platform': platform.platform(),
              'physical_memory_bytes': os.sysconf('SC_PAGE_SIZE') * os.sysconf('SC_PHYS_PAGES'),
              'cpu_count': os.cpu_count(),
              'stack_rlimit': list(resource.getrlimit(resource.RLIMIT_STACK)),
              'address_space_rlimit': list(resource.getrlimit(resource.RLIMIT_AS))}
    for name in ['/proc/meminfo', '/sys/fs/cgroup/memory.max', '/sys/fs/cgroup/memory.current']:
        try:
            result[name] = Path(name).read_text()
        except OSError as exc:
            result[name] = {'unavailable': str(exc)}
    return result


def balanced_shards(batches):
    shards = [{'shard': i, 'modules': [], 'references': 0} for i in range(8)]
    for batch in sorted(batches, key=lambda b: (-b['references'], b['name'])):
        target = min(shards, key=lambda s: (s['references'], len(s['modules']), s['shard']))
        target['modules'].append(batch['name'])
        target['references'] += batch['references']
    lookup = {b['name']: b for b in batches}
    for shard in shards:
        shard['modules'].sort()
        shard['indices'] = sorted(i for n in shard['modules'] for i in lookup[n]['indices'])
        shard['source_bytes'] = sum(lookup[n]['bytes'] for n in shard['modules'])
    return shards


def validate_plan(plan, manifest):
    assert plan['schema_version'] == 1
    assert plan['source_commit'] == SOURCE_PIN
    assert plan['reviewed_driver'] == {'path': DRIVER_PATH, 'sha256': DRIVER_SHA}
    assert set(plan['allowed_axioms']) == ALLOWED_AXIOMS
    assert plan['official_checker_run'] is False and plan['registered_problem_solved'] is False
    all_batches = manifest['batches']
    assert len(all_batches) == 38
    assert {b['name'] for b in all_batches} == {f'E107SupportBatchA639{i:02}' for i in range(38)}
    residual = [b for b in all_batches if b['name'] not in EXCLUDED]
    assert plan['residual_modules'] == residual
    assert len(residual) == 36
    assert plan['shards'] == balanced_shards(residual)
    hosted_indices = [i for b in residual for i in b['indices']]
    assert len(hosted_indices) == len(set(hosted_indices)) == 742
    excluded_rows = {b['name']: b for b in all_batches if b['name'] in EXCLUDED}
    assert {e['module'] for e in plan['excluded_native_passes']} == EXCLUDED
    for row in plan['excluded_native_passes']:
        batch = excluded_rows[row['module']]
        assert row['indices'] == batch['indices']
        assert row['source_git_blob'] == batch['git_blob']
        assert row['source_sha256'] == batch['sha256']
        assert row['native_command_phases'] == ['compile', 'kernel', 'axioms']
    excluded_indices = [i for b in excluded_rows.values() for i in b['indices']]
    assert len(excluded_indices) == len(set(excluded_indices)) == 66
    assert not set(excluded_indices) & set(hosted_indices)
    all_residual = set(excluded_indices) | set(hosted_indices)
    assert len(all_residual) == 808
    prior = manifest['prior']
    assert len(prior) == len(set(prior)) == 182
    assert not set(prior) & all_residual
    assert set(prior) | all_residual == set(range(990))
    assert plan['coverage'] == {
        'hosted_module_count': 36, 'hosted_indices': 742,
        'hosted_references': sum(b['references'] for b in residual),
        'excluded_native_indices': 66, 'full_residual_indices': 808}


def check_file_record(record):
    observed = file_record(Path(record['path']))
    assert observed == record, ('evidence changed', record['path'])


def authenticate_command(record):
    assert record['exit'] == 0 and not record.get('timed_out', False)
    assert record['no_error_diagnostic'] is True
    for name in ['stdout', 'stderr', 'resources']:
        assert record[name] is not None
        check_file_record(record[name])
    text = ''.join(Path(record[k]['path']).read_text(errors='replace') for k in ['stdout', 'stderr'])
    assert re.search(r'(^|\n).*\b(?:error|warning):', text) is None


def authenticate_axioms(record, names):
    authenticate_command(record)
    check_file_record(record['audit_source'])
    assert set(record['named_axioms']) == set(names)
    assert all(set(xs) <= ALLOWED_AXIOMS for xs in record['named_axioms'].values())
    stdout = Path(record['stdout']['path']).read_text()
    reports = {}
    for name, raw in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", stdout):
        assert name not in reports
        reports[name] = [x.strip() for x in raw.split(',') if x.strip()]
    for name in re.findall(r"'([^']+)' does not depend on any axioms", stdout):
        assert name not in reports
        reports[name] = []
    assert reports == record['named_axioms']


def run(args, results):
    repo, sdk, work = args.repo.resolve(strict=True), args.sdk.resolve(strict=True), args.work.resolve()
    assert re.fullmatch(r'[0-9a-f]{40}', args.event_sha)
    assert git(repo, 'rev-parse', 'HEAD').decode().strip() == args.event_sha
    assert not git(repo, 'status', '--porcelain=v1', '--untracked-files=no').strip()
    assert git(repo, 'rev-parse', SOURCE_PIN + '^{commit}').decode().strip() == SOURCE_PIN
    proof = results / 'proof'
    assert not work.exists(), 'Fresh work directory required; do not reuse a partial attempt'
    assert not proof.exists(), 'Fresh proof result directory required'
    assert not (results / 'shard-complete.json').exists()
    work.mkdir(parents=True, exist_ok=False)
    proof.mkdir(exist_ok=False)
    inputs = proof / 'inputs'
    inputs.mkdir()

    for path in [DRIVER_PATH, WRAPPER_PATH, PLAN_PATH, WORKFLOW_PATH]:
        source = repo / path
        assert source.read_bytes() == git(repo, 'show', args.event_sha + ':' + path)
        (inputs / source.name).write_bytes(source.read_bytes())
    driver_path = repo / DRIVER_PATH
    assert sha(driver_path.read_bytes()) == DRIVER_SHA
    assert Path(__file__).resolve() == (repo / WRAPPER_PATH).resolve()
    plan = json.loads((repo / PLAN_PATH).read_text())
    manifest_bytes = git(repo, 'show', SOURCE_PIN + ':' + plan['batch_manifest']['path'])
    assert len(manifest_bytes) == plan['batch_manifest']['bytes']
    assert sha(manifest_bytes) == plan['batch_manifest']['sha256']
    assert hashlib.sha1(b'blob ' + str(len(manifest_bytes)).encode() + b'\0' + manifest_bytes).hexdigest() == plan['batch_manifest']['git_blob']
    (inputs / 'batches.json').write_bytes(manifest_bytes)
    manifest = json.loads(manifest_bytes)
    validate_plan(plan, manifest)
    shard = plan['shards'][args.shard]

    spec = importlib.util.spec_from_file_location('reviewed_e107_verifier_3823', driver_path)
    assert spec and spec.loader
    verifier = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(verifier)
    # These are the only modifications to the imported verifier.
    for name, value in {'WORK': work, 'REPO': repo, 'OUT': proof / 'evidence',
                        'BASE': proof / 'base', 'TOOLCHAIN': sdk}.items():
        setattr(verifier, name, value)
    assert verifier.PIN == SOURCE_PIN
    assert verifier.EXPECTED_VERSION == plan['toolchain']['version']
    assert verifier.ALLOWED_AXIOMS == ALLOWED_AXIOMS
    assert verifier.BASE_MODULES == [b['module'] for b in plan['base_modules']]
    verifier.OUT.mkdir()
    verifier.BASE.mkdir()
    (verifier.OUT / 'batches.exact.json').write_bytes(manifest_bytes)

    setup = {name: file_record(results / name) for name in plan['toolchain']['workflow_setup_files']}
    assert os.environ.get('LEAN_ARCHIVE_SHA256') == plan['toolchain']['archive_sha256']
    archive_check = (results / 'toolchain-archive-check.log').read_text().strip()
    assert re.fullmatch(r'.*lean-4\.33\.1-linux\.tar\.zst: OK', archive_check)
    assert (results / 'lean-version.txt').read_text().strip() == verifier.EXPECTED_VERSION
    binaries = {'lean': verifier.fingerprint(sdk / 'bin/lean'),
                'leanchecker': verifier.fingerprint(sdk / 'bin/leanchecker')}
    assert binaries['lean']['sha256'] == plan['toolchain']['lean_binary_sha256']
    assert binaries['leanchecker']['sha256'] == plan['toolchain']['leanchecker_binary_sha256']
    logged = (results / 'native-binaries.sha256').read_text().splitlines()
    assert len(logged) == 2
    for line, name in zip(logged, ['lean', 'leanchecker']):
        digest, path = line.split(maxsplit=1)
        assert digest == binaries[name]['sha256']
        assert Path(path).resolve() == sdk / 'bin' / name
    version = subprocess.run([str(sdk / 'bin/lean'), '--version'], env=verifier.environment(),
                             cwd=verifier.BASE, capture_output=True, text=True, check=True)
    assert version.stdout.strip() == verifier.EXPECTED_VERSION and not version.stderr
    start = {'session': plan['session'], 'started_utc': now(), 'shard': args.shard,
             'source_commit': SOURCE_PIN, 'event_sha': args.event_sha,
             'plan': file_record(repo / PLAN_PATH), 'wrapper': file_record(repo / WRAPPER_PATH),
             'driver': file_record(driver_path), 'toolchain': plan['toolchain'],
             'toolchain_validation': 'Workflow authenticated exact archive before extraction; raw setup logs and exact installed binary/version checks are bound here.',
             'setup_files': setup, 'installed_binaries': binaries,
             'initial_memory': memory_snapshot(), 'fresh_work': str(work),
             'fresh_build_root': str(verifier.BASE),
             'official_checker_run': False, 'registered_problem_solved': False}
    write_json(results / 'shard-start.json', start)
    verifier.write_json(verifier.OUT / 'provenance.json', start)

    # Prepare only immutable sources before starting any proof process.
    base_sources = {b['module']: b for b in plan['base_modules']}
    assigned = {b['name']: b for b in plan['residual_modules'] if b['name'] in shard['modules']}
    for module in verifier.BASE_MODULES:
        assert verifier.source(module) == base_sources[module]
    for module in shard['modules']:
        verifier.source(module, assigned[module])
    assert not list(verifier.BASE.glob('*.olean')), 'No pre-existing proof objects may be reused'

    receipts = {}
    for module in verifier.BASE_MODULES:
        receipts[module] = verifier.verify(module)
    base_names = [f'OMA.E107CompactProof.b{i}' for i in range(49)]
    base_names += ['OMA.E107CompactProof.allBlocks', 'OMA.E107CompactProof.packedRows_eq',
                  'E107Optimized.LazyResolution.valid_of_reader_case', 'E107Copy91.certified',
                  'E107MaskCutA639.combine_holds', 'E107MaskCutA639.start',
                  'E107MaskCutA639.extend', 'E107MaskCutA639.finalize']
    base_axioms = verifier.axiom_audit('E107MaskCutA639', base_names)
    authenticate_axioms(base_axioms, base_names)
    verifier.write_json(verifier.OUT / 'base-complete.json', {
        'status': 'PASS', 'finished_utc': now(), 'modules': verifier.BASE_MODULES,
        'base': str(verifier.BASE), 'source_commit': SOURCE_PIN, 'event_sha': args.event_sha,
        'official_checker_run': False, 'registered_problem_solved': False})
    for module in shard['modules']:
        receipts[module] = verifier.verify(module, assigned[module], [module + '.refuted'])

    # Authenticate every saved stream, source and object again before completion.
    for module, receipt in receipts.items():
        assert receipt['status'] == 'PASS'
        expected_phases = ['compile', 'kernel'] + ([] if module in base_sources else ['axioms'])
        assert [c['phase'] for c in receipt['commands']] == expected_phases
        for command in receipt['commands']:
            authenticate_command(command)
        if module not in base_sources:
            authenticate_axioms(receipt['commands'][-1], [module + '.refuted'])
        source = verifier.BASE / (module + '.lean')
        assert sha(source.read_bytes()) == receipt['source']['sha256']
        assert source.read_bytes() == verifier.git_bytes(receipt['source']['repository_path'])
        check_file_record(receipt['object'])
        saved = verifier.OUT / 'modules' / (module + '.json')
        assert json.loads(saved.read_text()) == receipt
    authenticate_axioms(base_axioms, base_names)
    assert sha(driver_path.read_bytes()) == DRIVER_SHA
    assert file_record(repo / PLAN_PATH) == start['plan']
    assert file_record(repo / WRAPPER_PATH) == start['wrapper']
    assert file_record(sdk / 'bin/lean') == binaries['lean']
    assert file_record(sdk / 'bin/leanchecker') == binaries['leanchecker']
    assert git(repo, 'rev-parse', 'HEAD').decode().strip() == args.event_sha
    assert not git(repo, 'status', '--porcelain=v1', '--untracked-files=no').strip()
    for record in setup.values():
        check_file_record(record)
    complete = {'status': 'PASS', 'finished_utc': now(), 'shard': args.shard,
        'source_commit': SOURCE_PIN, 'event_sha': args.event_sha,
        'modules': shard['modules'], 'indices': shard['indices'], 'references': shard['references'],
        'base_modules': verifier.BASE_MODULES,
        'module_receipts': {m: file_record(verifier.OUT / 'modules' / (m + '.json')) for m in receipts},
        'base_axiom_receipt': file_record(verifier.OUT / 'commands/E107MaskCutA639.axioms.json'),
        'start_receipt': file_record(results / 'shard-start.json'), 'final_memory': memory_snapshot(),
        'staged_sources_and_objects': str(verifier.BASE),
        'scope': 'Only assigned finite direct refutations. Excluded native cases, complement and registered H2 are separate gates.',
        'official_checker_run': False, 'registered_problem_solved': False}
    write_json(results / 'shard-complete.json', complete)
    print(json.dumps({'status': 'PASS', 'shard': args.shard, 'modules': shard['modules'],
                      'indices_count': len(shard['indices'])}), flush=True)


def main():
    parser = argparse.ArgumentParser()
    for name in ['repo', 'work', 'results', 'sdk']:
        parser.add_argument('--' + name, required=True, type=Path)
    parser.add_argument('--shard', required=True, type=int, choices=range(8))
    parser.add_argument('--event-sha', required=True)
    args = parser.parse_args()
    results = args.results.resolve()
    assert results.is_dir(), 'Workflow setup result directory is required'
    try:
        run(args, results)
    except BaseException as exc:
        (results / 'wrapper-failure.traceback.txt').write_text(traceback.format_exc())
        write_json(results / 'shard-failure.json', {
            'status': 'FAIL', 'observed_utc': now(), 'shard': args.shard,
            'source_commit': SOURCE_PIN, 'event_sha': args.event_sha,
            'exception_type': type(exc).__name__, 'exception': str(exc),
            'official_checker_run': False, 'registered_problem_solved': False})
        raise
    finally:
        files = {p.relative_to(results).as_posix(): file_record(p)
                 for p in sorted(results.rglob('*')) if p.is_file() and p.name != 'wrapper-files.json'}
        write_json(results / 'wrapper-files.json', {'observed_utc': now(), 'files': files})


if __name__ == '__main__':
    main()
