#!/usr/bin/env python3
"""Read-only complete archive/publication reconciliation; never invokes Lean."""
import gzip
import hashlib
import json
import math
from pathlib import Path, PurePosixPath
import re
import tarfile
from datetime import datetime, timezone

ROOT = Path(__file__).resolve().parent
RUNNER = 'd682b25a76b18663b2508a4cb075140beb35c8e5d0fb87ce702e6252a02ed044'
RUNTIME = '58c5e235efa0908e5a04b8d14a8cbdfc308ad8fb8f4ef733ac08eee0b91be99a'
ROWS = (703, 704, 705)
ACTIVATION = '242299eaa530f1f2c5a2a5a931370a1c72fbd2b4'
CLAIM = 'fa6d47d0b10be51f8057bf99f62a86647745c670'
RUN_ID = '49244516746'
RUN_ATTEMPT = '1'


def need(ok, message):
    if not ok:
        raise RuntimeError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def blob(data):
    return hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()


def binding(data):
    return {'bytes': len(data), 'sha256': sha(data), 'git_blob': blob(data)}


def parse_index(data):
    index = {}
    for line in data.decode().splitlines():
        digest, name = line.split('  ', 1)
        path = PurePosixPath(name)
        need(re.fullmatch('[0-9a-f]{64}', digest) is not None and name not in index, 'Invalid index entry')
        need(not path.is_absolute() and '..' not in path.parts and str(path) == name and '\\' not in name, 'Unsafe index path')
        index[name] = digest
    return index


def stream_checks(base, commands, members, hashes, generation=False):
    total, samples_count, peak, duration = 0, 0, 0, 0.0
    for i, command in enumerate(commands):
        need(command['index'] == i and command['status'] == 'passed' and command['exit_code'] == 0 and
             command['failure_reason'] is None, 'Nonpassing or misordered command')
        expected_timeout = 300 if generation or i else 30
        need(command['timeout_seconds'] == expected_timeout and command['rss_limit_mib'] == 3500, 'Command cap differs')
        need(set(command['environment']) == {'PATH', 'LEAN_PATH', 'LANG', 'LC_ALL', 'TMPDIR'}, 'Unexpected process environment')
        for field in ('stdout', 'stderr', 'resources'):
            entry = command[field]
            actual = hashes[base + entry['path']]
            need(actual['bytes'] == entry['bytes'] and actual['sha256'] == entry['sha256'], 'Raw command stream binding differs')
            total += 1
        need(not members[base + command['stderr']['path']], 'Command stderr is not empty')
        samples = [json.loads(line) for line in members[base + command['resources']['path']].decode().splitlines()]
        need(samples and max(sample['rss_bytes'] for sample in samples) == command['peak_sampled_group_rss_bytes'], 'Sampled peak differs')
        need(all(0 <= sample['rss_bytes'] <= 3500 * 1024 * 1024 and
                 0 <= sample['elapsed_seconds'] <= expected_timeout for sample in samples), 'Recorded sample exceeds policy')
        need(command['elapsed_seconds'] <= expected_timeout, 'Command elapsed time exceeds policy')
        samples_count += len(samples)
        peak = max(peak, command['peak_sampled_group_rss_bytes'])
        duration = max(duration, command['elapsed_seconds'])
    return {'commands': len(commands), 'raw_stream_files': total, 'resource_samples': samples_count,
            'peak_sampled_group_rss_bytes': peak, 'maximum_command_seconds': duration}


def audit_row(row, members, hashes, summary):
    base = f'row{row}/canonical/'
    result = json.loads(members[base + 'result.json'])
    manifest = json.loads(members[base + 'source-manifest.json'])
    reconstruction = json.loads(members[f'row{row}/reconstruction-result.json'])
    commands = json.loads(members[base + 'commands.json'])
    count = len(manifest['sources'])
    outer = next(item for item in summary['rows'] if item['row'] == row)
    need(result['status'] == reconstruction['status'] == outer['status'] == 'passed' and outer['exit_code'] == 0, 'Row gate did not pass')
    need(reconstruction['run_kind'] == 'NEW_HOSTED_GENERATION' and reconstruction['row'] == row,
         'Generation identity differs')
    need(count == reconstruction['segments'] + 6 and len(manifest['axiom_targets']) == reconstruction['segments'] + 23 and
         reconstruction['canonical_modules'] == count and reconstruction['canonical_commands'] == 2 * count + 3,
         'Dynamic generation/canonical inventory differs')
    allocated = outer['outer_wall_seconds']
    need(isinstance(allocated, (float, int)) and math.isfinite(allocated) and 0 < allocated <= 7200 and
         reconstruction['outer_reconstruction_seconds'] == allocated and
         reconstruction['outer_deadline_from_module_start'] is True,
         'Whole-child remaining-time budget binding differs')
    need(reconstruction['canonical_exit_code'] == 0 and
         0 < reconstruction['outer_canonical_wall_seconds'] <= allocated,
         'Canonical wrapper budget or exit differs')
    need('--outer-seconds' in outer['argv'] and
         float(outer['argv'][outer['argv'].index('--outer-seconds') + 1]) == allocated,
         'Child argv budget differs')
    for status in (outer, reconstruction):
        need(not any(status.get(key) for key in
                     ('failure', 'outer_timeout', 'overall_timeout', 'interrupted', 'unsafe_to_continue')),
             'Successful row contains failure or timeout evidence')
        need(not status.get('descendant_cleanup', {}).get('running_survivors'), 'Surviving descendants')
    for field in ('stdout', 'stderr'):
        entry = outer[field]
        found = hashes[entry['path']]
        need(found['bytes'] == entry['bytes'] and found['sha256'] == entry['sha256'],
             'Outer wrapper raw-stream binding differs')
    need(not members[outer['stderr']['path']], 'Outer wrapper stderr is not empty')
    for field in ('canonical-wrapper.stdout', 'canonical-wrapper.stderr'):
        entry = reconstruction[field]
        found = hashes[f'row{row}/' + entry['path']]
        need(all(found[key] == entry[key] for key in ('bytes', 'sha256', 'git_blob')),
             'Canonical wrapper raw-stream binding differs')
    need(not members[f'row{row}/canonical-wrapper.stderr'], 'Canonical wrapper stderr is not empty')

    need(result['commands_passed'] == result['commands_total'] == len(commands) == 2 * count + 3, 'Canonical command count differs')
    need(result['source_manifest_sha256'] == reconstruction['canonical_manifest_sha256'] == sha(members[base + 'source-manifest.json']), 'Manifest digest differs')
    need(result['runner_sha256'] == RUNNER == sha(members[base + 'verify.py']) and
         result['runtime_manifest_sha256'] == RUNTIME == sha(members[base + 'runtime-manifest.json']), 'Bundled runner/runtime pin differs')
    need(result['compile_seconds'] == result['kernel_seconds'] == 300 and result['memory_mib'] == 3500, 'Canonical policy changed')
    need(result['stock_checker_verdict'] is None and result['upstream_publication'] is None and result.get('finished_utc'), 'Scope or completion differs')
    need(outer['canonical_receipt_sha256'] == reconstruction['canonical_receipt_sha256'] == sha(members[base + 'result.json']), 'Outer canonical binding differs')
    need(outer['reconstruction_receipt_sha256'] == sha(members[f'row{row}/reconstruction-result.json']), 'Generation receipt binding differs')
    object_paths = {entry['path'][:-5] + '.olean' for entry in manifest['sources']} | {'VerificationAxiomAudit.olean'}
    need({obj['path'] for obj in result['objects']} == object_paths, 'Compiled object inventory differs')
    for obj in result['objects']:
        found = hashes[base + 'project/' + obj['path']]
        need(found['sha256'] == obj['sha256'] and found['bytes'] == obj['bytes'], 'Compiled object bytes differ')
    for source in manifest['sources']:
        expected = {key: source[key] for key in ('bytes', 'sha256', 'git_blob')}
        for name in (base + 'project/' + source['path'], f'row{row}/generated-source/' + source['path']):
            need(hashes[name] == expected, 'Frozen source bytes differ: ' + name)
    for source in manifest['inputs']:
        for name in (f'row{row}/generated-source/' + source['path'], base + 'project/' + source['path']):
            need(hashes[name] == {key: source[key] for key in ('bytes', 'sha256', 'git_blob')}, 'Original input bytes differ')
    for field in ('sources_before', 'sources_after', 'snapshot_sources_after'):
        source_entries = manifest['sources'] + manifest['inputs']
        expected = {entry['path']: {key: entry[key] for key in ('bytes', 'sha256', 'git_blob')} for entry in source_entries}
        recorded = {entry['path']: {key: entry[key] for key in ('bytes', 'sha256', 'git_blob')} for entry in result[field]}
        need(recorded == expected, 'Before/after/snapshot source receipt differs')
        for entry in result[field]:
            if 'source_audit' in entry:
                need(not entry['source_audit']['disallowed_tokens'] and entry['source_audit']['strict_options_preserved'], 'Source audit failed')
    for stage in ('runtime_before', 'runtime_after'):
        value = result[stage]
        need(value['status'] == 'passed' and value['files_and_symlinks'] == 3811 and
             value['compiler_commit'] == '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' and
             value['release_sha256'] == '890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235', 'Runtime inventory receipt differs')
    lean, checker = result['toolchain_root'] + '/bin/lean', result['toolchain_root'] + '/bin/leanchecker'
    strict = [lean, '--trust=0', '-j1', '-DElab.async=false', '-DwarningAsError=true', '-M3500']
    expected_commands = [('compiler-version', [lean, '--version'], 'version')]
    for entry in manifest['sources']:
        path, module = entry['path'], entry['module']
        expected_commands += [('compile-' + module, strict + ['-o', path[:-5] + '.olean', path], ''),
                              ('kernel-' + module, [checker, '--verbose', module], 'replaying ' + module + '\n')]
    expected_commands += [('compile-axiom-audit', strict + ['-o', 'VerificationAxiomAudit.olean', 'VerificationAxiomAudit.lean'], 'axioms'),
                          ('kernel-axiom-audit', [checker, '--verbose', 'VerificationAxiomAudit'], 'replaying VerificationAxiomAudit\n')]
    stats = stream_checks(base, commands, members, hashes)
    for command, (label, argv, stdout_kind) in zip(commands, expected_commands):
        need(command['label'] == label and command['argv'] == argv, 'Canonical command order/argv differs')
        need(command['cwd'] == command['environment']['LEAN_PATH'] and command['cwd'].endswith('/canonical/project'), 'Canonical cwd differs')
        stdout = members[base + command['stdout']['path']].decode()
        if stdout_kind == 'version':
            need(stdout.strip() == result['compiler_version'] and 'version 4.33.1,' in stdout and
                 'commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in stdout, 'Compiler version differs')
        elif stdout_kind != 'axioms':
            need(stdout == stdout_kind, 'Strict compile or kernel replay output differs')
    reports = []
    for line in members[base + commands[-2]['stdout']['path']].decode().splitlines():
        match = re.fullmatch(r"'([^']+)' depends on axioms: \[(.*)\]", line)
        if match:
            reports.append({'declaration': match[1], 'axioms': match[2].split(', ') if match[2] else []})
        else:
            match = re.fullmatch(r"'([^']+)' does not depend on any axioms", line)
            need(match is not None, 'Unrecognized raw axiom report')
            reports.append({'declaration': match[1], 'axioms': []})
    need(reports == result['axiom_reports'] and [r['declaration'] for r in reports] == manifest['axiom_targets'], 'Raw axiom reports differ')
    need(all(set(report['axioms']) <= {'propext', 'Classical.choice', 'Quot.sound'} for report in reports), 'Unapproved named axiom')
    generation_base = f'row{row}/generation-evidence/'
    generation_commands = json.loads(members[generation_base + 'commands.json'])
    need(len(generation_commands) == 5, 'Generation command coverage differs')
    generation_stats = stream_checks(generation_base, generation_commands, members, hashes, generation=True)
    dependencies = ['PureNumericDefault.lean', 'lemmas/H3ResidualF2f3/Composition.lean', 'lemmas/H3SegmentedF2f3/Adapter.lean']
    expected_generation = [('generation-input-' + Path(path).stem, strict + ['-o', path[:-5] + '.olean', path]) for path in dependencies]
    expected_generation += [('untrusted-full-cursor-generation', strict + ['--run', f'GenerateRow{row}.lean'])]
    for command, (label, argv) in zip(generation_commands[:4], expected_generation):
        need(command['label'] == label and command['argv'] == argv, 'Generation command identity differs')
    for command in generation_commands[:3]:
        need(not members[generation_base + command['stdout']['path']], 'Generation dependency compile emitted diagnostics')
    emitter = generation_commands[-1]
    need(emitter['label'] == 'literal-proof-emitter' and emitter['argv'] ==
         [outer['argv'][0], '-I', emitter['cwd'] + '/generate_modules.py'], 'Emitter command identity differs')
    return {'row': row, 'source_modules': count, 'compiled_objects': len(result['objects']), 'named_axiom_reports': len(reports),
            'canonical': stats, 'generation': generation_stats, 'result_sha256': sha(members[base + 'result.json']),
            'source_manifest_sha256': sha(members[base + 'source-manifest.json']),
            'actual_actions': reconstruction['actual_actions'], 'encoded_actions': reconstruction['encoded_actions'],
            'zero_code_tail_actions': reconstruction['zero_code_tail_actions'], 'segments': reconstruction['segments']}


def main():
    started = datetime.now(timezone.utc).isoformat()
    metadata_bytes = (ROOT / 'publication-metadata.json').read_bytes()
    metadata = json.loads(metadata_bytes)
    spec_bytes = (ROOT / 'publication-spec.json').read_bytes()
    spec = json.loads(spec_bytes)
    for key in ('publication_commit', 'publication_prefix', 'tree_sha'):
        need(metadata[key] == spec[key], 'Publication metadata is not the independently pinned object')
    need(spec['activation_commit'] == ACTIVATION and str(spec['run_id']) == RUN_ID and
         str(spec['run_attempt']) == RUN_ATTEMPT and spec['rows'] == list(ROWS),
         'Wrong activation/run/row pin')

    tree = {entry['path']: entry for entry in metadata['tree']}
    need(len(tree) == len(metadata['tree']) == spec['publication_files'] and all(entry['mode'] == '100644' for entry in tree.values()), 'Publication tree inventory differs')
    top = {path: content.encode() for path, content in metadata['top_files'].items()}
    index = parse_index(top['SHA256SUMS'])
    need(set(index) | {'SHA256SUMS'} == set(tree), 'Publication index coverage differs')
    archive = (ROOT / 'complete-evidence.tar.gz').read_bytes()
    archive_metadata = json.loads(top['archive.json'])
    need(binding(archive) == spec['archive'] and len(archive) == archive_metadata['bytes'] and
         sha(archive) == archive_metadata['sha256'], 'Archive binary digest differs')
    need(blob(archive) == tree['complete-evidence.tar.gz']['git_blob'], 'Archive Git blob differs')
    members, hashes = {}, {}
    with gzip.open(ROOT / 'complete-evidence.tar.gz', 'rb') as gz:
        with tarfile.open(fileobj=gz, mode='r|') as tf:
            for info in tf:
                path = PurePosixPath(info.name)
                need(info.isfile() and info.name not in members and not path.is_absolute() and '..' not in path.parts and
                     str(path) == info.name and '\\' not in info.name, 'Invalid archive member')
                data = tf.extractfile(info).read()
                need(len(data) == info.size, 'Truncated archive member')
                members[info.name] = data
                hashes[info.name] = binding(data)
        while gz.read(1048576):
            pass
    need(len(members) == archive_metadata['files'] == spec['archive_members'], 'Archive member count differs')
    mirrors = {'raw': 0, 'readable-lean': 0}
    for path, entry in tree.items():
        if path in top:
            found = binding(top[path])
        elif path == 'complete-evidence.tar.gz':
            found = binding(archive)
        else:
            kind, relative = path.split('/', 1)
            need(kind in mirrors and relative in hashes, 'Unrecognized publication payload')
            found = hashes[relative]
            mirrors[kind] += 1
        need(found['bytes'] == entry['bytes'] and found['git_blob'] == entry['git_blob'], 'Authenticated Git publication blob differs: ' + path)
        if path != 'SHA256SUMS':
            need(found['sha256'] == index[path], 'Publication SHA256 index differs: ' + path)
    need(top['summary.json'] == members['summary.json'], 'Summary mirror differs')
    readable = json.loads(top['readable-lean-index.json'])
    need({entry['path'] for entry in readable} == {path for path in tree if path.startswith('readable-lean/')}, 'Readable Lean inventory differs')
    for entry in readable:
        found = hashes[entry['path'][len('readable-lean/'):]]
        need(found['bytes'] == entry['bytes'] and found['sha256'] == entry['sha256'], 'Readable Lean binding differs')
    indexes = {}
    for path, data in members.items():
        if not path.endswith('/SHA256SUMS'):
            continue
        prefix = path[:-len('SHA256SUMS')]
        evidence_index = parse_index(data)
        actual = {name[len(prefix):] for name in members if name.startswith(prefix) and PurePosixPath(name).name != 'SHA256SUMS'}
        need(set(evidence_index) == actual, 'Nested evidence inventory differs: ' + path)
        for relative, digest in evidence_index.items():
            need(hashes[prefix + relative]['sha256'] == digest, 'Nested evidence member differs')
        indexes[path] = len(evidence_index)
    summary = json.loads(top['summary.json'])
    need(summary['status'] == 'passed' and [entry['row'] for entry in summary['rows']] == list(ROWS), 'Hosted run did not pass')
    need(summary['workflow_commit'] == ACTIVATION and summary['claim_commit'] == CLAIM and
         str(summary['run_id']) == RUN_ID and str(summary['run_attempt']) == RUN_ATTEMPT,
         'Hosted summary activation/run identity differs')
    need(summary['resource_limits'] == {'per_command_seconds': 300, 'memory_mib': 3500,
         'outer_row_seconds': 7200.0, 'overall_execution_seconds': 16200.0,
         'packaging_publication_margin_seconds': 1800.0}, 'Shared wrapper allocation policy differs')
    need(math.isfinite(summary['execution_elapsed_seconds']) and
         0 <= summary['execution_elapsed_seconds'] < 16200 and
         not any(summary.get(key) for key in ('failure', 'overall_timeout', 'unsafe_to_continue')),
         'Shared execution budget was exhausted or contains failure')
    controls_bytes = (ROOT / 'expected-controls.json').read_bytes()
    controls = json.loads(controls_bytes)
    need(len(controls) == 16 and {name for name in members if name.startswith('controls/')} ==
         {'controls/' + entry['name'] for entry in controls}, 'Frozen control inventory differs')
    for entry in controls:
        need(hashes['controls/' + entry['name']] == {key: entry[key] for key in ('bytes', 'sha256', 'git_blob')},
             'Published executed control bytes differ from activated bytes')
    need(hashes['controls/run.py']['sha256'] == '663bfa9af9e25e5819b7a5ad292072aeadff29b9cb2493e9dd0386a57c87482a' and
         hashes['controls/reconstruct.py']['sha256'] == '69c8daefdcd3510690afcd8d2ba4e2ef115053f0d328ae212c83164320b2c8ab',
         'Activated wrapper/controller pins differ')
    rows = [audit_row(row, members, hashes, summary) for row in ROWS]
    inventory_bytes = (json.dumps(hashes, indent=2, sort_keys=True) + '\n').encode()
    (ROOT / 'archive-member-inventory.json').write_bytes(inventory_bytes)
    report = {'status': 'ACCEPTED_ALL_THREE_EXACT_ORIGINAL_ROW_TRIPLES_AND_COMPLETE_PUBLICATION',
              'session_id': 'sess-20261214-0603-7a76', 'started_utc': started,
              'finished_utc': datetime.now(timezone.utc).isoformat(), 'publication_commit': metadata['publication_commit'],
              'publication_prefix': metadata['publication_prefix'], 'publication_tree': metadata['tree_sha'],
              'publication_files_authenticated': len(tree), 'publication_index_sha256': sha(top['SHA256SUMS']),
              'publication_mirrors_verified': mirrors, 'archive': {**archive_metadata, 'git_blob': blob(archive),
                  'complete_gzip_crc_validated': True, 'uncompressed_file_bytes': sum(entry['bytes'] for entry in hashes.values())},
              'nested_indexes_verified': indexes, 'rows': rows, 'member_inventory_sha256': sha(inventory_bytes),
              'auditor_sha256': sha(Path(__file__).read_bytes()), 'metadata_sha256': sha(metadata_bytes),
              'publication_spec_sha256': sha(spec_bytes), 'expected_controls_sha256': sha(controls_bytes),
              'activation_commit': ACTIVATION, 'run_id': RUN_ID, 'run_attempt': RUN_ATTEMPT,
              'executed_frozen_controls_authenticated': len(controls), 'overall_allocation_policy': summary['resource_limits'],
              'overall_execution_seconds_observed': summary['execution_elapsed_seconds'],
              'authentication_method': 'Every archive byte is independently hashed. Every raw/readable publication mirror matches both its Git blob ID in the connector-authenticated immutable tree and its SHA256 in the published index. All other publication payloads were read directly and their Git blob/SHA256 bindings checked.',
              'scope': 'Exact row703/704/705 triples only. Complete binary/member/index/object/source/raw-stream reconciliation; no Lean execution, native fetch or remote ref mutation. No whole-H3, stock-checker, upstream publication or merge verdict.'}
    (ROOT / 'acceptance.json').write_text(json.dumps(report, indent=2, sort_keys=True) + '\n')
    print(json.dumps(report, sort_keys=True), flush=True)


if __name__ == '__main__':
    main()
